-- Prove2me | Definitions.hex_d2.hex_9f.Def_PPSLattice_Hybrid56LWEReduction
-- name    : PPSLattice_Hybrid56LWEReduction
-- status  : Definition
-- author  : @studer
-- created : 2026-12-08T23:47:22.373909+00:00
-- url     : https://prove2.me/theorems/d29f1520-d07b-5868-a75f-d9a068068b56
-- title:
--   Ideal two-block LWE simulation of PPS Hybrids 5 and 6
-- statement:
--   The ideal adaptive LWE simulation supplies the public CRS and the two latent syndrome blocks, then runs the exact nonce-abort hybrid continuation.
-- source:
--   Goyal–Yadugiri, New Results in Adaptively-Secure Broadcast Encryption and Succinct Computational Secret Sharing from Standard Lattices, Theorems 4.13 and 4.26, transition from Hybrid 5 to Hybrid 6.

import Definitions.hex_26.hex_15.Def_PPSLattice_MiddleHybridGames
import Definitions.hex_8f.hex_25.Def_PPSLattice_lweSample
import Mathlib.Data.Fin.Tuple.Basic

open QAlgorithms.Complexity
open scoped ENNReal BigOperators
set_option autoImplicit false
set_option maxHeartbeats 2500000

namespace PPSLattice

def vectorSplit {α : Type} (a b : ℕ) : (Fin (a+b) → α) ≃ (Fin a → α) × (Fin b → α) where
  toFun x := (fun i => x (Fin.castAdd b i),fun j => x (Fin.natAdd a j))
  invFun x := Fin.append x.1 x.2
  left_inv x := by
    funext i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · exact Fin.append_left _ _ _
    · exact Fin.append_right _ _ _
  right_inv x := by
    apply Prod.ext <;> funext i
    · exact Fin.append_left _ _ _
    · exact Fin.append_right _ _ _

end PPSLattice

namespace PPSLattice

def matrixSplit {α : Type} (n a b : ℕ) :
    Matrix (Fin n) (Fin (a+b)) α ≃ Matrix (Fin n) (Fin a) α × Matrix (Fin n) (Fin b) α where
  toFun A := (Matrix.of fun i => (vectorSplit a b (A i)).1,Matrix.of fun i => (vectorSplit a b (A i)).2)
  invFun x := Matrix.of fun i => (vectorSplit a b).symm (x.1 i,x.2 i)
  left_inv A := by ext i j; exact congrFun ((vectorSplit a b).symm_apply_apply (A i)) j
  right_inv x := by
    apply Prod.ext <;> ext i j
    · exact congrFun (congrArg Prod.fst ((vectorSplit a b).apply_symm_apply (x.1 i,x.2 i))) j
    · exact congrFun (congrArg Prod.snd ((vectorSplit a b).apply_symm_apply (x.1 i,x.2 i))) j

end PPSLattice

namespace PPSLattice

abbrev LWESamplePair (q n m : ℕ) :=
  Matrix (Fin n) (Fin m) (ZMod q) × (Fin m → ZMod q)

abbrev LWETwoBlock (q n a b : ℕ) :=
  Matrix (Fin n) (Fin a) (ZMod q) × Matrix (Fin n) (Fin b) (ZMod q) ×
    (Fin a → ZMod q) × (Fin b → ZMod q)

def lweSyndrome {q n m : ℕ} (A : Matrix (Fin n) (Fin m) (ZMod q))
    (s : Fin n → ZMod q) (e : Fin m → ZMod q) : Fin m → ZMod q :=
  fun j => (∑ i, s i * A i j)+e j

def lweSplit (q n a b : ℕ) (z : LWESamplePair q n (a+b)) : LWETwoBlock q n a b :=
  let M := matrixSplit n a b z.1
  let y := vectorSplit a b z.2
  (M.1,M.2,y.1,y.2)

end PPSLattice

namespace PPSLattice

/-- Two public matrix blocks, each uniform. The real syndromes share the
same secret, while the error blocks and all uniform-world vectors are independent. -/
noncomputable def lweBlocksLaw (q n a b : ℕ) (χ : ℝ) (real : Bool) : PMF (LWETwoBlock q n a b) :=
  (uniformMat q n a).bind fun A => (uniformMat q n b).bind fun B =>
    if real then
      (iidVec (uniformZq q) n).bind fun s =>
        (iidVec (dGaussZq q χ) a).bind fun e =>
          (iidVec (dGaussZq q χ) b).map fun f =>
            (A,B,lweSyndrome A s e,lweSyndrome B s f)
    else
      (iidVec (uniformZq q) a).bind fun e =>
        (iidVec (uniformZq q) b).map fun f => (A,B,e,f)

end PPSLattice

namespace PPSLattice

abbrev HalfProjection (P : Params) (lam N : ℕ) :=
  Matrix (Fin (P.n lam N)) (Fin lam) (ZMod (P.q lam N)) ×
    (Fin (Nat.clog 2 N * P.m lam N) → ZMod (P.q lam N)) ×
    (Fin lam → ZMod (P.q lam N))

noncomputable def hybrid56Mu (payload : Bool) (lam : ℕ) (muA : Str) : PMF Str :=
  if payload then PMF.pure muA else AvgPHETH.uniformDist lam

noncomputable def hybrid56Tag (P : Params) (lam N : ℕ) :=
  iidVec (tgLaw (P.q lam N) (P.B lam N)) lam

noncomputable def hybrid56Smudge (P : Params) (lam N : ℕ) :=
  iidVec ((unifInt ⌊Real.sqrt (P.m lam N) * P.chit lam N⌋₊).map
    fun z : ℤ => (z : ZMod (P.q lam N))) lam

noncomputable def hybrid56PackCoins (P : Params) (lam N : ℕ) :=
  iidVec (MinSumClust.unifOr (Finset.range (2^(Nat.clog 2 (P.q lam N)+lam)/(P.q lam N))) 0)
    (Nat.clog 2 N * P.m lam N + P.n lam N * lam + lam)

def affineRaw56 (P : Params) (H : HomEval)
    (lam N istar : ℕ) (crs : Str) (S : Finset ℕ) (latent : HalfProjection P lam N)
    (mu : Str) (tg et : Fin lam → ZMod (P.q lam N))
    (r : Fin (Nat.clog 2 N * P.m lam N + P.n lam N * lam + lam) → ℕ) : Str :=
  let q := P.q lam N
  let n := P.n lam N
  let m := P.m lam N
  let a := Nat.clog 2 N*m
  let A := decMat q n a crs
  let HS := H.evalFX q n m (Nat.clog 2 N) A (memCircuit N S) (encvec N istar)
  let Pm := latent.1
  let c := latent.2.1
  let u := latent.2.2
  let d : Fin lam → ZMod q := fun j =>
    (∑ k : Fin a, c k * (HS * gadgetInv q n m Pm) k j) + et j + tg j -
      u j
  let h := List.ofFn fun j : Fin lam => xor (round2 (tg j)) (mu.getD j.val false)
  encElems q lam 0 (List.ofFn r)
    (List.ofFn c ++ List.ofFn (fun t : Fin (n*lam) =>
      Pm (finProdFinEquiv.symm t).1 (finProdFinEquiv.symm t).2) ++ List.ofFn d) ++ h

/-- The common postprocessing of the two public LWE matrix blocks and
their syndrome vectors in mode and payload experiments. -/
noncomputable def ppsLWEProjectionRaw (P : Params) (H : HomEval) (payload : Bool)
    (lam N istar : ℕ) (crs muA : Str) (latent : HalfProjection P lam N)
    (S : Finset ℕ) : PMF Str :=
  (hybrid56Mu payload lam muA).bind fun mu =>
    (hybrid56Tag P lam N).bind fun tg =>
      (hybrid56Smudge P lam N).bind fun et =>
        (hybrid56PackCoins P lam N).map (fun r => affineRaw56 P H lam N istar crs S latent mu tg et r)

/-- Conditional matrix/syndrome blocks from the rewritten real Figure 1
experiment. The public CRS matrix is fixed here. -/
noncomputable def hybrid56RealLatent (P : Params) (payload : Bool)
    (lam N istar : ℕ) (crs : Str) : PMF (HalfProjection P lam N) :=
  let q := P.q lam N
  let n := P.n lam N
  let m := P.m lam N
  let a := Nat.clog 2 N*m
  let M := decMat q n a crs - kronG q n m (Nat.clog 2 N) (encvec N istar)
  (iidVec (uniformZq q) n).bind fun s =>
    (iidVec (dGaussZq q (P.chi lam N)) a).bind fun e =>
      (uniformMat q n lam).bind fun Pm =>
        (if payload then iidVec (dGaussZq q (P.chi lam N)) lam else PMF.pure (fun _ => 0)).map fun ep =>
          (Pm,lweSyndrome M s e,if payload then lweSyndrome Pm s ep else fun _ => 0)

/-- Conditional uniform syndrome blocks for Hybrid 6. -/
noncomputable def hybrid56UniformLatent (P : Params) (payload : Bool)
    (lam N : ℕ) : PMF (HalfProjection P lam N) :=
  let q := P.q lam N
  let n := P.n lam N
  let a := Nat.clog 2 N * P.m lam N
  (iidVec (uniformZq q) a).bind fun c =>
    (uniformMat q n lam).bind fun Pm =>
      (if payload then iidVec (uniformZq q) lam else PMF.pure (fun _ => 0)).map fun u =>
        (Pm,c,u)

end PPSLattice

namespace PPSLattice

/-- User-facing CRS and latent challenge-key data obtained from the two LWE
blocks. The public matrix is shifted by the gadget term of the guessed index. -/
def liftHybrid56Challenge (P : Params) (payload : Bool) (lam N istar : ℕ)
    (w : LWETwoBlock (P.q lam N) (P.n lam N) (Nat.clog 2 N * P.m lam N) lam) :
    Str × HalfProjection P lam N :=
  let q := P.q lam N
  let n := P.n lam N
  let m := P.m lam N
  let D := kronG q n m (Nat.clog 2 N) (encvec N istar)
  (encMat q (w.1+D),w.2.1,w.2.2.1,if payload then w.2.2.2 else fun _ => 0)

end PPSLattice

namespace PPSLattice

noncomputable def hybrid56AfterCRS (P : Params) (K : Str → RestrictedDec.Circuit)
    (sC : ℕ → ℕ → ℕ → ℕ → ℕ) (H : HomEval) (F : SEPRF) (G : Garb)
    (payload : Bool) (A : RestrictedDec.Adversary) (lam N istar : ℕ)
    (state nonce crs : Str) (rawLaw : Finset ℕ → PMF Str) : PMF Bool :=
  let E := construction46 P K sC H F G
  let q := P.q lam N
  let n := P.n lam N
  let m := P.m lam N
  let L := c46L P sC G lam N
  (G.setup lam (sC lam N n q) (c46InLen P lam N)).bind fun gk =>
    (F.sim1 lam L nonce).bind fun eqKey =>
      (AvgPHETH.uniformDist L).bind fun maskedChallenge =>
        let mat := decMat q n (Nat.clog 2 N * m) crs
        let inp := fun S => encMat q (H.evalF q n m (Nat.clog 2 N) mat (memCircuit N S))
        let keyLaw := middleKeyLaw G F eqKey gk maskedChallenge inp (G.inpGarb gk ∘ inp) rawLaw
        runMiddleHybrid E A lam N crs (BeyondDS.tup [eqKey,gk]) istar payload nonce
          keyLaw (A.p.eval lam) state (BeyondDS.tup [crs,BeyondDS.tup [nonce,maskedChallenge]])

end PPSLattice

namespace PPSLattice

/-- Exact ideal adaptive LWE game producing the middle-hybrid trace from one
challenge after the recipient count has been selected. -/
noncomputable def ppsHybrid56LWE (P : Params) (K : Str → RestrictedDec.Circuit)
    (sC : ℕ → ℕ → ℕ → ℕ → ℕ) (H : HomEval) (F : SEPRF) (G : Garb)
    (payload : Bool) (A : RestrictedDec.Adversary) (lam : ℕ) (real : Bool) : PMF Bool :=
  (A.activate lam [] (BeyondDS.tup [])).bind fun r0 =>
    let fs := BeyondDS.untup r0.2
    let N := decBin (fs.getD 0 [])
    let istar := decBin (fs.getD 1 [])
    let muA := fs.getD 2 []
    if istar ∈ Finset.Icc 1 N ∧ (payload = true → muA.length = lam) then
      (AvgPHETH.uniformDist lam).bind fun nonce =>
        (lweSample (P.q lam N) (P.n lam N) (Nat.clog 2 N*P.m lam N+lam)
          (P.chi lam N) real).bind fun lw =>
            let z := liftHybrid56Challenge P payload lam N istar
              (lweSplit (P.q lam N) (P.n lam N) (Nat.clog 2 N*P.m lam N) lam lw)
            hybrid56AfterCRS P K sC H F G payload A lam N istar r0.1 nonce z.1
              (ppsLWEProjectionRaw P H payload lam N istar z.1 muA z.2)
    else PMF.uniformOfFintype Bool

end PPSLattice



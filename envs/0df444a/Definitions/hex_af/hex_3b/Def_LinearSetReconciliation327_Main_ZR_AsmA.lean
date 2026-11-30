-- Prove2me | Definitions.hex_af.hex_3b.Def_LinearSetReconciliation327_Main_ZR_AsmA
-- name    : LinearSetReconciliation327_Main_ZR_AsmA
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T18:31:18.652127+00:00
-- url     : https://prove2.me/theorems/af3bbffb-35c1-4843-b0c4-a90816034c24
-- title:
--   Theorem 6.5 library chunk AsmA
-- statement:
--   Packaged library chunk for the formal proof of Theorem 6.5 (main guarantee) of *Linear Set Reconciliation with $O(d)$ Additive Redundancy*: a word-RAM top layer that runs the Theorem 5.1 hinted sketches, the Pinsketch decoder (Proposition 2.1) and the CR sketch (Proposition 2.3) as black boxes inside a verified emulator, together with the length, time and failure-probability accounting of Section 6.
-- source:
--   Linear Set Reconciliation with O(d) Additive Redundancy, Section 6 (Theorem 6.5, PDF p.31)

import Definitions.hex_94.hex_02.Def_LinearSetReconciliation327_Main_Top65
import Definitions.hex_d1.hex_f8.Def_LinearSetReconciliation327_Main_ZR_Base

set_option maxHeartbeats 4000000

section
open Finset
namespace LinearSetReconciliation327.Main.Z
open LinearSetReconciliation327.Main
noncomputable section
def pick : ℕ → St → St → St → St
  | 0, a, _, _ => a
  | 1, _, b, _ => b
  | _, _, _, c => c
def modeEx : Ex := .det (.c dMode)
def selSt (a b c : St) : St := .ite modeEx (.ite (.sub modeEx (.c 1)) c b) a
def upPre : List Instr := [.imm 1 dVB, .qDet 1 1, .store 1 0]
def decPost : List Instr := [.imm 2 dVB, .qDet 2 2, .load 0 2, .imm 3 1, .add 2 2 3, .load 1 2, .halt]
def upProg (G : EmuGen) (progs : List Program) (t0 t1 t2 : St) : Program :=
  upPre ++ (selSt t0 t1 t2).compile G progs upPre.length ++ [.halt]
def decProg (G : EmuGen) (progs : List Program) (d0 d1 d2 : St) : Program :=
  (selSt d0 d1 d2).compile G progs 0 ++ decPost
def Concl (progUp progDec : Program) (cW Cl Cu Cd : ℝ) (pl pu : ℕ) (n d : ℕ) (ε : ℝ) : Prop :=
  let lam : ℕ := ⌈lg (1 / ε)⌉₊
  ∃ (W M : ℕ) (spec : TableSpec) (det : ℕ → ℕ)
    (H : spec.Seed → (Fin n → ZMod 2) →ₗ[ZMod 2] (Fin M → ZMod 2)),
    WidthOK W n cW (lg n) ∧ spec.Fits W ∧ wordsOf W M ≤ 2 ^ W ∧
    (M : ℝ) ≤ L n d + Cl * d + Cl * (lam : ℝ) * lg n ^ pl ∧
    (∀ r, ColumnWeightLE (H r) (Cu * lg n ^ pu)) ∧
    (∀ r, TogglesWithin progUp (spec.env W det r) (H r) (Cu * lg n ^ pu)) ∧
    (∀ (r : spec.Seed) (y : Fin M → ZMod 2), ∃ s' : RAMState,
      HaltsWithin progDec (spec.env W det r)
        (Cd * (d : ℝ) * Real.exp (Cd * lg (lg n) ^ 2)) (decoderStart W y []) s') ∧
    (∀ x : Fin n → ZMod 2, (univ.filter fun i => x i = 1).card ≤ d →
      1 - ε ≤ prU (fun r : spec.Seed => ∃ s' : RAMState,
        HaltsWithin progDec (spec.env W det r)
          (Cd * (d : ℝ) * Real.exp (Cd * lg (lg n) ^ 2)) (decoderStart W (H r x) []) s' ∧
        OutputsSupport s' x))
def T51 (progUp progDec : Program) (cW α C₁ C₂ C₃ Cu Cd : ℝ) (p₁ pu : ℕ) : Prop :=
  0 < cW ∧ 0 ≤ α ∧ 0 ≤ C₁ ∧ 0 ≤ C₂ ∧ 0 ≤ C₃ ∧ 0 < Cu ∧ 0 < Cd ∧
      ∀ n lam N X Y : ℕ, 2 ≤ n → 1 ≤ lam → 1 ≤ N → N ≤ n → X ≤ N → Y ≤ N →
        ∃ (W M : ℕ) (spec : TableSpec) (det : ℕ → ℕ)
          (H : spec.Seed → (Fin N → ZMod 2) →ₗ[ZMod 2] (Fin M → ZMod 2)),
          WidthOK W n cW (lg n) ∧ spec.Fits W ∧ wordsOf W M ≤ 2 ^ W ∧
          (M : ℝ) ≤ (1 + C₁ / lg n) * ((X : ℝ) + α * hN N Y) + C₂ * ((N : ℝ) / lg n ^ 8) +
            C₃ * (lam : ℝ) * lg n ^ p₁ ∧
          (∀ r, ColumnWeightLE (H r) (Cu * lg n ^ pu)) ∧
          (∀ r, TogglesWithin progUp (spec.env W det r) (H r) (Cu * lg n ^ pu)) ∧
          (∀ (r : spec.Seed) (y : Fin M → ZMod 2) (J : List ℕ), J.Nodup → (∀ v ∈ J, v < N) →
            ∃ s' : RAMState, HaltsWithin progDec (spec.env W det r)
              (Cd * (N : ℝ) * Real.exp (Cd * lg (lg n) ^ 2)) (decoderStart W y J) s') ∧
          (∀ (x : Fin N → ZMod 2) (J : List ℕ), J.Nodup → (∀ v ∈ J, v < N) → J.length ≤ X →
            ((univ.filter fun i : Fin N => x i = 1 ∧ i.val ∉ J).card ≤ Y) →
            prU (fun r : spec.Seed => ¬ ∃ s' : RAMState,
                HaltsWithin progDec (spec.env W det r)
                  (Cd * (N : ℝ) * Real.exp (Cd * lg (lg n) ^ 2)) (decoderStart W (H r x) J) s' ∧
                OutputsSupport s' x) ≤ ((2 : ℝ) ^ lam)⁻¹)
def P21 (progDec : Program) (K cW : ℝ) (p : ℕ) : Prop :=
  0 < K ∧ 0 < cW ∧
      ∀ (N t : ℕ), 1 ≤ N → t ≤ N →
      ∀ (F : Type) [Field F] [Algebra (ZMod 2) F]
        (w : ℕ) (_hw : w = ⌈lg ((N : ℝ) + 1)⌉₊)
        (b : Module.Basis (Fin w) (ZMod 2) F) (ι : ℕ → F)
        (_h0 : ∀ v < N, ι v ≠ 0) (_hinj : Set.InjOn ι (Set.Iio N)),
        IsLinearMap (ZMod 2) (pin (N := N) ι t) ∧
        Function.Bijective (pinBits (t := t) b) ∧
        (∃ (W : ℕ) (det : ℕ → ℕ), WidthOK W N cW (w : ℝ) ∧ wordsOf W (t * w) ≤ 2 ^ W ∧
          ∀ y : Fin (t * w) → ZMod 2, ∃ s' : RAMState,
            HaltsWithin progDec (detEnv W det) (K * ((t : ℝ) + w + 1) ^ p)
              (decoderStart W y []) s' ∧
            (s'.regs 2 ≠ 0 →
              ∃ x : Fin N → ZMod 2,
                (univ.filter fun i => x i = 1).card ≤ t ∧ pinBits b (pin ι t x) = y ∧
                  OutputsSupport s' x) ∧
            (s'.regs 2 = 0 →
              ¬ ∃ x : Fin N → ZMod 2,
                (univ.filter fun i => x i = 1).card ≤ t ∧ pinBits b (pin ι t x) = y)) ∧
        (∀ x x' : Fin N → ZMod 2, (univ.filter fun i => x i = 1).card ≤ t →
          (univ.filter fun i => x' i = 1).card ≤ t → pin ι t x = pin ι t x' → x = x') ∧
        (∃ ops : List (Bool × ℕ × ℕ), (ops.length : ℝ) ≤ K * ((t : ℝ) + 1) ∧
          ∃ out : Fin t → ℕ, ∀ (a : F) (s : Fin t → F) (j : Fin t),
            (slpEval (a :: List.ofFn s) ops).getD (out j) 0 = s j + a ^ (2 * j.val + 1)) ∧
        (∀ (x : Fin N → ZMod 2) (i : Fin N),
          (univ.filter fun p => pinBits b (pin ι t (x + Pi.single i 1)) p ≠
            pinBits b (pin ι t x) p).card ≤ t * w) ∧
        (∀ (a : ℕ) (ha : a ≤ t) (x : Fin N → ZMod 2) (j : Fin a),
          pin ι t x (Fin.castLE ha j) = pin ι a x j)
def P23 (progUp progDec : Program) (K cW : ℝ) : Prop :=
  0 < K ∧ 0 < cW ∧
      ∀ N t : ℕ, 1 ≤ N → t ≤ N →
        ∃ (W R : ℕ) (det : ℕ → ℕ) (H : (Fin N → ZMod 2) →ₗ[ZMod 2] (Fin R → ZMod 2)),
          WidthOK W N cW (lg ((N : ℝ) + 2)) ∧ wordsOf W R ≤ 2 ^ W ∧
          (R : ℝ) ≤ K * ((t : ℝ) * lg ((N : ℝ) + 2) ^ 2) ∧
          ColumnWeightLE H (K * lg ((N : ℝ) + 2) ^ 2) ∧
          TogglesWithin progUp (detEnv W det) H (K * lg ((N : ℝ) + 2) ^ 2) ∧
          ∀ x : Fin N → ZMod 2, (univ.filter fun i => x i = 1).card ≤ t →
            ∃ s' : RAMState,
              HaltsWithin progDec (detEnv W det)
                (K * max 1 ((t : ℝ) * lg ((t : ℝ) + 2) * lg ((N : ℝ) + 2)))
                (decoderStart W (H x) []) s' ∧
              OutputsSupport s' x
noncomputable def fuDec5 (Cd : ℝ) (n d : ℕ) : ℕ := ⌊Cd * (d : ℝ) * Real.exp (Cd * lg (lg n) ^ 2)⌋₊
noncomputable def fuUp5 (Cu : ℝ) (pu n : ℕ) : ℕ := ⌊Cu * lg n ^ pu⌋₊
noncomputable def fuPin (K : ℝ) (p B w : ℕ) : ℕ := ⌊K * ((B : ℝ) + w + 1) ^ p⌋₊
noncomputable def fuUpCR (K : ℝ) (n : ℕ) : ℕ := ⌊K * lg ((n : ℝ) + 2) ^ 2⌋₊
noncomputable def fuDecCR (K : ℝ) (n t : ℕ) : ℕ :=
  ⌊K * max 1 ((t : ℝ) * lg ((t : ℝ) + 2) * lg ((n : ℝ) + 2))⌋₊
def linOfCols {n M : ℕ} (c : Fin n → Fin M → ZMod 2) :
    (Fin n → ZMod 2) →ₗ[ZMod 2] (Fin M → ZMod 2) where
  toFun x := ∑ i, x i • c i
  map_add' x y := by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' a x := by simp only [Pi.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum,
    RingHom.id_apply]
structure Inst2 (F : Type) [Field F] [Fintype F] [Algebra (ZMod 2) F] where
  P : TopParams
  b : Module.Basis (Fin P.w) (ZMod 2) F
  ι : ℕ → F
  hw : 1 ≤ P.w
  Ws : Fin P.ell → ℕ
  Ms : Fin P.ell → ℕ
  cspec : Fin P.ell → TableSpec
  cdet : Fin P.ell → ℕ → ℕ
  cH : (s : Fin P.ell) → (cspec s).Seed → (Fin P.d → ZMod 2) →ₗ[ZMod 2] (Fin (Ms s) → ZMod 2)
  cFuelUp : ℕ
  cFuelDec : ℕ
  Wp : ℕ → ℕ
  pdet : ℕ → ℕ → ℕ
  pFuel : ℕ
  Wcr : ℕ
  R : ℕ
  crdet : ℕ → ℕ
  Hcr : (Fin P.n → ZMod 2) →ₗ[ZMod 2] (Fin R → ZMod 2)
  crFuelUp : ℕ
  crFuelDec : ℕ
namespace Inst2
variable {F : Type} [Field F] [Fintype F] [Algebra (ZMod 2) F] (I : Inst2 F)
noncomputable def Mtot : ℕ := boOf I.Ms I.P.ell + I.R
def topSpec : TableSpec where
  permSizes := I.P.n :: (List.ofFn fun s => (I.cspec s).permSizes).flatten
  coeffShapes := (I.P.d * I.P.B, 2 ^ I.P.w - 1) ::
    (List.ofFn fun s => (I.cspec s).coeffShapes).flatten
  coeff_pos := by
    intro p hp
    rcases List.mem_cons.mp hp with h | h
    · subst h
      have h1 := I.hw
      have h2 : 2 ≤ 2 ^ I.P.w := by
        calc 2 = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ I.P.w := Nat.pow_le_pow_right (by norm_num) h1
      show 0 < 2 ^ I.P.w - 1
      omega
    · obtain ⟨l, hl, hpl⟩ := List.mem_flatten.mp h
      obtain ⟨s, rfl⟩ := List.mem_ofFn.mp hl
      exact (I.cspec s).coeff_pos p hpl
def permOff (s : Fin I.P.ell) : ℕ :=
  1 + ∑ t : Fin I.P.ell, if t.val < s.val then (I.cspec t).permSizes.length else 0
def coeffOff (s : Fin I.P.ell) : ℕ :=
  1 + ∑ t : Fin I.P.ell, if t.val < s.val then (I.cspec t).coeffShapes.length else 0
noncomputable def lrOf (r : I.topSpec.Seed) : (I.P.scheme I.b I.ι).LocalSeed :=
  (specPerm I.topSpec r 0 I.P.n,
    fun j a => unitOf I.b (specCoeff I.topSpec r 0 (j.val * I.P.B + a.val)))
noncomputable def cseed (r : I.topSpec.Seed) (s : Fin I.P.ell) : (I.cspec s).Seed :=
  compChildSeed I.topSpec r I.cspec s
noncomputable def D (r : I.topSpec.Seed) : M2 F where
  P := I.P
  b := I.b
  ι := I.ι
  lr := I.lrOf r
  Ws := I.Ws
  Ms := I.Ms
  Hs := fun s => I.cH s (I.cseed r s)
  Ecs := fun s => (I.cspec s).env (I.Ws s) (I.cdet s) (I.cseed r s)
  Wp := I.Wp
  Ep := fun i => detEnv (I.Wp i) (I.pdet i)
  Wcr := I.Wcr
  R := I.R
  Hcr := I.Hcr
  Ecr := detEnv I.Wcr I.crdet
end Inst2
structure Hyps2 (progs : List Program) (cF : ℕ) {F : Type} [Field F] [Fintype F]
    [Algebra (ZMod 2) F] (I : Inst2 F) : Prop where
  hA : I.P.A = 10
  hC' : 1 ≤ I.P.C'
  args : I.P.Args
  reg : I.P.RowColumnRegime
  addr : I.P.IsAddress I.ι
  card : Fintype.card F = 2 ^ I.P.w
  cW : ∀ s, 1 ≤ I.Ws s ∧ Nat.clog 2 I.P.n ≤ I.Ws s ∧ I.Ws s ≤ cF * Nat.clog 2 I.P.n
  cFits : ∀ s, (I.cspec s).Fits (I.Ws s)
  cWords : ∀ s, wordsOf (I.Ws s) (I.Ms s) ≤ 2 ^ I.Ws s
  cTog : ∀ s ρ, TogglesWithin (progs.getD kHup [])
    ((I.cspec s).env (I.Ws s) (I.cdet s) ρ) (I.cH s ρ) (I.cFuelUp : ℝ)
  cDec : ∀ s ρ (y : Fin (I.Ms s) → ZMod 2) (J : List ℕ), J.Nodup → (∀ v ∈ J, v < I.P.d) →
    ∃ s' : RAMState, HaltsWithin (progs.getD kHdec [])
      ((I.cspec s).env (I.Ws s) (I.cdet s) ρ) (I.cFuelDec : ℝ) (decoderStart (I.Ws s) y J) s'
  pW : ∀ i ≤ I.P.B, 1 ≤ I.Wp i ∧ I.Wp i ≤ cF * Nat.clog 2 I.P.n
  pWords : ∀ i ≤ I.P.B, wordsOf (I.Wp i) (i * I.P.w) ≤ 2 ^ I.Wp i
  pDec : ∀ i ≤ I.P.B, ∀ y : Fin (i * I.P.w) → ZMod 2, ∃ s' : RAMState,
    HaltsWithin (progs.getD kPdec []) (detEnv (I.Wp i) (I.pdet i)) (I.pFuel : ℝ)
      (decoderStart (I.Wp i) y []) s' ∧
    (s'.regs 2 ≠ 0 → ∃ x : Fin I.P.N → ZMod 2, (Finset.univ.filter fun v => x v = 1).card ≤ i ∧
        pinBits I.b (pin I.ι i x) = y ∧ OutputsSupport s' x) ∧
    (s'.regs 2 = 0 → ¬ ∃ x : Fin I.P.N → ZMod 2, (Finset.univ.filter fun v => x v = 1).card ≤ i ∧
        pinBits I.b (pin I.ι i x) = y)
  rW : 1 ≤ I.Wcr ∧ Nat.clog 2 I.P.n ≤ I.Wcr ∧ I.Wcr ≤ cF * Nat.clog 2 I.P.n
  rWords : wordsOf I.Wcr I.R ≤ 2 ^ I.Wcr
  rTog : TogglesWithin (progs.getD kCup []) (detEnv I.Wcr I.crdet) I.Hcr (I.crFuelUp : ℝ)
  fuels : I.cFuelUp < 2 ^ (cF * Nat.clog 2 I.P.n) ∧ I.cFuelDec < 2 ^ (cF * Nat.clog 2 I.P.n) ∧
    I.pFuel < 2 ^ (cF * Nat.clog 2 I.P.n) ∧ I.crFuelUp < 2 ^ (cF * Nat.clog 2 I.P.n) ∧
    I.crFuelDec < 2 ^ (cF * Nat.clog 2 I.P.n)
noncomputable def hintL (P : TopParams) {F : Type} [Field F] [Fintype F] [Algebra (ZMod 2) F]
    (b : Module.Basis (Fin P.w) (ZMod 2) F) (ι : ℕ → F) (lr : (P.scheme b ι).LocalSeed)
    (x : Finset ℕ) (s : Fin P.ell) : List ℕ :=
  ((List.finRange P.d).filter fun j =>
    decide ((P.scheme b ι).exactPred lr x ∅ s j = none)).map Fin.val
def childOK (progs : List Program) {F : Type} [Field F] [Fintype F] [Algebra (ZMod 2) F]
    (I : Inst2 F) (x : Finset ℕ) (s : Fin I.P.ell) (lr : (I.P.scheme I.b I.ι).LocalSeed)
    (ρ : (I.cspec s).Seed) : Prop :=
  ∃ s' : RAMState, HaltsWithin (progs.getD kHdec []) ((I.cspec s).env (I.Ws s) (I.cdet s) ρ)
    (I.cFuelDec : ℝ)
    (decoderStart (I.Ws s)
      (I.cH s ρ (vecOf I.P.d ((I.P.scheme I.b I.ι).exactChildInput lr x ∅ s)))
      (hintL I.P I.b I.ι lr x s)) s' ∧
    OutputsSupport s' (vecOf I.P.d ((I.P.scheme I.b I.ι).exactChildInput lr x ∅ s))
end
end LinearSetReconciliation327.Main.Z
end

section
open Finset
namespace LinearSetReconciliation327.Main.Z
open LinearSetReconciliation327.Main
theorem aw_modeEx_eval {E : RAMEnv} (hW : 8 ≤ E.W) {k : ℕ} (hk : k ≤ 2) (hmode : E.det dMode = k)
    (m : ℕ → ℕ) : modeEx.eval E m = k := by
  have h8 : (2 : ℕ) ^ 8 ≤ 2 ^ E.W := Nat.pow_le_pow_right (by norm_num) hW
  have h0 : E.det 0 = k := hmode
  show E.det (dMode % 2 ^ E.W) % 2 ^ E.W = k
  rw [show dMode = 0 from rfl, Nat.zero_mod, h0]
  exact Nat.mod_eq_of_lt (by omega)
theorem aw_sub_eval {E : RAMEnv} (hW : 8 ≤ E.W) {k : ℕ} (hk : k ≤ 2) (hmode : E.det dMode = k)
    (m : ℕ → ℕ) : (Ex.sub modeEx (.c 1)).eval E m = (k + 2 ^ E.W - 1) % 2 ^ E.W := by
  have h8 : (2 : ℕ) ^ 8 ≤ 2 ^ E.W := Nat.pow_le_pow_right (by norm_num) hW
  have e1 : (1 : ℕ) % 2 ^ E.W = 1 := Nat.mod_eq_of_lt (by omega)
  rw [Ex.eval, aw_modeEx_eval hW hk hmode, Ex.eval, e1]
theorem aw_wp_sel {G : EmuGen} {progs : List Program} (hG : LenOK G) {E : RAMEnv} (hW : 8 ≤ E.W)
    {k : ℕ} (hk : k ≤ 2) (hmode : E.det dMode = k) {a b c : St} {m : ℕ → ℕ}
    {Q : ℕ → (ℕ → ℕ) → Prop} (h : WP G progs E (pick k a b c) m Q) :
    WP G progs E (selSt a b c) m (fun c' m' => ∃ c0, c' ≤ c0 + 10 ∧ Q c0 m') := by
  have h8 : (2 : ℕ) ^ 8 ≤ 2 ^ E.W := Nat.pow_le_pow_right (by norm_num) hW
  have hev := aw_modeEx_eval hW hk hmode m
  have hsub := aw_sub_eval hW hk hmode m
  have hsz : modeEx.size = 2 := rfl
  have hsz' : (Ex.sub modeEx (.c 1)).size = 4 := rfl
  unfold selSt
  interval_cases k
  · refine wp_ite (by decide) (fun h0 => absurd hev h0) (fun _ => ?_)
    exact wp_mono h (fun c1 m1 hq => ⟨c1, by rw [hsz]; omega, hq⟩)
  · refine wp_ite (by decide) (fun _ => ?_) (fun h0 => absurd hev (by rw [h0]; norm_num))
    refine wp_ite (by decide) (fun h1 => absurd ?_ h1) (fun _ => ?_)
    · rw [hsub, show 1 + 2 ^ E.W - 1 = 2 ^ E.W by omega, Nat.mod_self]
    · exact wp_mono h (fun c1 m1 hq => ⟨c1, by rw [hsz, hsz']; omega, hq⟩)
  · refine wp_ite (by decide) (fun _ => ?_) (fun h0 => absurd hev (by rw [h0]; norm_num))
    refine wp_ite (by decide) (fun _ => ?_) (fun h1 => absurd h1 ?_)
    · exact wp_mono h (fun c1 m1 hq => ⟨c1, by rw [hsz, hsz']; omega, hq⟩)
    · rw [hsub, show 2 + 2 ^ E.W - 1 = 1 + 2 ^ E.W by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega)]
      norm_num
theorem aw_up_get (G : EmuGen) (progs : List Program) (t0 t1 t2 : St) :
    (upProg G progs t0 t1 t2)[0]? = some (.imm 1 dVB) ∧
    (upProg G progs t0 t1 t2)[1]? = some (.qDet 1 1) ∧
    (upProg G progs t0 t1 t2)[2]? = some (.store 1 0) := by
  simp [upProg, upPre]
theorem aw_up_pre (G : EmuGen) (progs : List Program) (t0 t1 t2 : St) {E : RAMEnv}
    (hW : 8 ≤ E.W) {M : ℕ} (y : Fin M → ZMod 2) (i : ℕ) :
    ((step (upProg G progs t0 t1 t2) E)^[3] (initState (packMem E.W y) i 0 0)).pc = 3 ∧
    ((step (upProg G progs t0 t1 t2) E)^[3] (initState (packMem E.W y) i 0 0)).mem =
      togStart E y i := by
  obtain ⟨h0, h1, h2⟩ := aw_up_get G progs t0 t1 t2
  have h8 : (2 : ℕ) ^ 8 ≤ 2 ^ E.W := Nat.pow_le_pow_right (by norm_num) hW
  have e6 : dVB % 2 ^ E.W = dVB := Nat.mod_eq_of_lt (by simp only [dVB]; omega)
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  simp [step, initState, h0, h1, h2, e6, togStart]
theorem aw_up_place {G : EmuGen} {progs : List Program} (hG : LenOK G) (t0 t1 t2 : St) :
    (∀ j < (selSt t0 t1 t2).len G progs, (upProg G progs t0 t1 t2)[3 + j]? =
      ((selSt t0 t1 t2).compile G progs 3)[j]?) ∧
    (upProg G progs t0 t1 t2)[3 + (selSt t0 t1 t2).len G progs]? = some .halt := by
  have hl := St.compile_length hG (progs := progs) (selSt t0 t1 t2) 3
  have hpre : upPre.length = 3 := rfl
  refine ⟨fun j hj => ?_, ?_⟩
  · rw [upProg, List.append_assoc, List.getElem?_append_right (by omega), hpre,
      show 3 + j - 3 = j by omega, List.getElem?_append_left (by omega)]
  · rw [upProg, List.append_assoc, List.getElem?_append_right (by omega), hpre,
      show 3 + (selSt t0 t1 t2).len G progs - 3 = (selSt t0 t1 t2).len G progs by omega,
      List.getElem?_append_right (by omega), hl, Nat.sub_self]
    rfl
theorem asm_toggles {G : EmuGen} {progs : List Program} {t0 t1 t2 : St} (hG : LenOK G)
    {E : RAMEnv} (hW : 8 ≤ E.W) {k : ℕ} (hk : k ≤ 2) (hmode : E.det dMode = k)
    {n M : ℕ} (H : (Fin n → ZMod 2) →ₗ[ZMod 2] (Fin M → ZMod 2)) (T : ℝ)
    (hwp : ∀ (y : Fin M → ZMod 2) (i : Fin n),
      WP G progs E (pick k t0 t1 t2) (togStart E y i.val) (fun c m' => (c : ℝ) + 64 ≤ T ∧
        ∀ addr < wordsOf E.W M, m' addr = packMem E.W (y + H (Pi.single i 1)) addr)) :
    TogglesWithin (upProg G progs t0 t1 t2) E H T := by
  intro y i
  obtain ⟨hpc3, hmem3⟩ := aw_up_pre G progs t0 t1 t2 hW y i.val
  obtain ⟨hplace, hhalt⟩ := aw_up_place (progs := progs) hG t0 t1 t2
  obtain ⟨k1, hk1p, c0, hc0, hT, hmem⟩ :=
    aw_wp_sel hG hW hk hmode (hwp y i) (upProg G progs t0 t1 t2) 3 _ hplace hpc3 hmem3
  refine ⟨_, ⟨k1 + 3, ?_, (Function.iterate_add_apply _ k1 3 _), ?_⟩, hmem⟩
  · have : (k1 : ℝ) ≤ c0 + 10 := by exact_mod_cast hc0
    push_cast; linarith
  · simp only [Halted, hk1p, hhalt]
theorem aw_dec_place {G : EmuGen} {progs : List Program} (hG : LenOK G) (d0 d1 d2 : St) :
    (∀ j < (selSt d0 d1 d2).len G progs, (decProg G progs d0 d1 d2)[0 + j]? =
      ((selSt d0 d1 d2).compile G progs 0)[j]?) ∧
    (∀ i < 7, (decProg G progs d0 d1 d2)[(selSt d0 d1 d2).len G progs + i]? = decPost[i]?) := by
  have hl := St.compile_length hG (progs := progs) (selSt d0 d1 d2) 0
  refine ⟨fun j hj => ?_, fun i hi => ?_⟩
  · rw [decProg, Nat.zero_add, List.getElem?_append_left (by omega)]
  · rw [decProg, List.getElem?_append_right (by omega), hl, Nat.add_sub_cancel_left]
section Post
variable {P : Program} {E : RAMEnv} {L : ℕ}
theorem aw_post_get (hP : ∀ i < 7, P[L + i]? = decPost[i]?) :
    P[L]? = some (.imm 2 dVB) ∧ P[L + 1]? = some (.qDet 2 2) ∧ P[L + 2]? = some (.load 0 2) ∧
    P[L + 3]? = some (.imm 3 1) ∧ P[L + 4]? = some (.add 2 2 3) ∧
    P[L + 5]? = some (.load 1 2) ∧ P[L + 6]? = some .halt := by
  exact ⟨hP 0 (by norm_num), hP 1 (by norm_num), hP 2 (by norm_num), hP 3 (by norm_num),
    hP 4 (by norm_num), hP 5 (by norm_num), hP 6 (by norm_num)⟩
theorem aw_post_pc (hP : ∀ i < 7, P[L + i]? = decPost[i]?) (s : RAMState) (hs : s.pc = L) :
    ∀ j, ((step P E)^[j] s).pc = L + min j 6 := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6⟩ := aw_post_get hP
  intro j
  induction j with
  | zero => simpa using hs
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    set t := (step P E)^[j] s
    by_cases hj : j < 6
    · rw [min_eq_left hj.le] at ih
      rw [min_eq_left (by omega : j + 1 ≤ 6)]
      interval_cases j
      · rw [Nat.add_zero] at ih; simp [step, h0, ih]
      · simp [step, h1, ih]
      · simp [step, h2, ih]
      · simp [step, h3, ih]
      · simp [step, h4, ih]
      · simp [step, h5, ih]
    · rw [min_eq_right (by omega : 6 ≤ j)] at ih
      rw [min_eq_right (by omega : 6 ≤ j + 1)]
      simp [step, h6, ih]
theorem aw_post_run (hW : 8 ≤ E.W) (hP : ∀ i < 7, P[L + i]? = decPost[i]?) (s : RAMState)
    (hs : s.pc = L) :
    ((step P E)^[6] s).pc = L + 6 ∧ ((step P E)^[6] s).mem = s.mem ∧
    ((step P E)^[6] s).regs 0 = s.mem (E.det dVB % 2 ^ E.W) % 2 ^ E.W ∧
    ((step P E)^[6] s).regs 1 = s.mem ((E.det dVB % 2 ^ E.W + 1) % 2 ^ E.W) % 2 ^ E.W := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6⟩ := aw_post_get hP
  have h8 : (2 : ℕ) ^ 8 ≤ 2 ^ E.W := Nat.pow_le_pow_right (by norm_num) hW
  have e6 : dVB % 2 ^ E.W = dVB := Nat.mod_eq_of_lt (by simp only [dVB]; omega)
  have e1 : (1 : ℕ) % 2 ^ E.W = 1 := Nat.mod_eq_of_lt (by omega)
  obtain ⟨pc, regs, mem⟩ := s
  simp only at hs
  subst hs
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  simp [step, h0, h1, h2, h3, h4, h5, e6, e1]
end Post
theorem aw_bits_sum_lt (w : ℕ) : ∑ k ∈ range w, 2 ^ k < 2 ^ w := by
  induction w with
  | zero => simp
  | succ w ih => rw [sum_range_succ, pow_succ]; omega
theorem aw_packMem_lt (W : ℕ) (hW : 0 < W) {M : ℕ} (y : Fin M → ZMod 2) (a : ℕ) :
    packMem W y a < 2 ^ W := by
  classical
  unfold packMem
  rw [← Finset.sum_filter]
  have hinj : Set.InjOn (fun p : Fin M => p.val % W)
      ↑(Finset.univ.filter (fun p : Fin M => p.val / W = a ∧ y p = 1)) := by
    intro p hp p' hp' heq
    simp only [Finset.coe_filter, Finset.mem_univ, true_and] at hp hp'
    have heq' : p.val % W = p'.val % W := heq
    refine Fin.ext ?_
    rw [← Nat.div_add_mod p.val W, hp.1, ← Nat.div_add_mod p'.val W, hp'.1, heq']
  rw [← Finset.sum_image (f := fun b => 2 ^ b) hinj]
  refine lt_of_le_of_lt (Finset.sum_le_sum_of_subset ?_) (aw_bits_sum_lt W)
  intro b hb
  simp only [Finset.mem_image] at hb
  obtain ⟨p, _, rfl⟩ := hb
  exact Finset.mem_range.mpr (Nat.mod_lt _ hW)
theorem aw_step_mem_lt (P : Program) (E : RAMEnv) (s : RAMState)
    (hr : ∀ k, s.regs k < 2 ^ E.W) (hm : ∀ a, s.mem a < 2 ^ E.W) :
    ∀ a, (step P E s).mem a < 2 ^ E.W := by
  intro a
  cases hpc : P[s.pc]? with
  | none => simpa [step, hpc] using hm a
  | some instr =>
      cases instr <;>
        simp only [step, hpc] <;>
        first
          | exact hm a
          | (simp only [Function.update_apply]
             split
             · exact hr _
             · exact hm a)
theorem aw_iter_bdd (P : Program) (E : RAMEnv) (s : RAMState)
    (hr : ∀ k, s.regs k < 2 ^ E.W) (hm : ∀ a, s.mem a < 2 ^ E.W) (j : ℕ) :
    (∀ k, ((step P E)^[j] s).regs k < 2 ^ E.W) ∧ (∀ a, ((step P E)^[j] s).mem a < 2 ^ E.W) := by
  induction j with
  | zero => exact ⟨hr, hm⟩
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    exact ⟨step_regs_lt P E _ ih.1, aw_step_mem_lt P E _ ih.1 ih.2⟩
theorem aw_dstart_bdd {E : RAMEnv} (hW : 8 ≤ E.W) {M : ℕ} (y : Fin M → ZMod 2)
    (hM : wordsOf E.W M < 2 ^ E.W) :
    (∀ k, (decoderStart E.W y []).regs k < 2 ^ E.W) ∧
    (∀ a, (decoderStart E.W y []).mem a < 2 ^ E.W) := by
  have hp : 0 < 2 ^ E.W := Nat.two_pow_pos _
  refine ⟨fun k => ?_, fun a => ?_⟩
  · simp only [decoderStart, initState, List.length_nil]
    split_ifs <;> omega
  · simp only [decoderStart, initState, hintMem]
    split_ifs
    · exact aw_packMem_lt E.W (by omega) y a
    · simp [hp]
theorem aw_outputs {n : ℕ} {s : RAMState} {m : ℕ → ℕ} {VB : ℕ} {x : Fin n → ZMod 2}
    (h0 : s.regs 0 = m VB) (h1 : s.regs 1 = m (VB + 1)) (hm : s.mem = m)
    (h : OutputsSupport (outState m VB) x) : OutputsSupport s x := by
  have e : outList s = outList (outState m VB) := by
    simp [outList, outState, h0, h1, hm]
  unfold OutputsSupport at h ⊢
  rw [e]; exact h
theorem asm_halts {G : EmuGen} {progs : List Program} {d0 d1 d2 : St} (hG : LenOK G)
    {E : RAMEnv} (hW : 8 ≤ E.W) {k : ℕ} (hk : k ≤ 2) (hmode : E.det dMode = k)
    {M : ℕ} (T : ℝ) (y : Fin M → ZMod 2)
    (hwp : WP G progs E (pick k d0 d1 d2) (decStart E y) (fun c _ => (c : ℝ) + 64 ≤ T)) :
    ∃ s' : RAMState, HaltsWithin (decProg G progs d0 d1 d2) E T (decoderStart E.W y []) s' := by
  obtain ⟨hplace, hpost⟩ := aw_dec_place (progs := progs) hG d0 d1 d2
  obtain ⟨k1, hk1p, c0, hc0, hT⟩ :=
    aw_wp_sel hG hW hk hmode hwp (decProg G progs d0 d1 d2) 0 (decoderStart E.W y []) hplace rfl rfl
  rw [Nat.zero_add] at hk1p
  obtain ⟨hp6, -, -, -⟩ := aw_post_run hW hpost _ hk1p
  obtain ⟨-, -, -, -, -, -, h6⟩ := aw_post_get hpost
  refine ⟨_, ⟨6 + k1, ?_, (Function.iterate_add_apply _ 6 k1 _), ?_⟩⟩
  · have : (k1 : ℝ) ≤ c0 + 10 := by exact_mod_cast hc0
    push_cast; linarith
  · simp only [Halted, hp6, h6]
theorem aw_same_k {P : Program} {E : RAMEnv} {L : ℕ} (hP : ∀ i < 7, P[L + i]? = decPost[i]?)
    {s : RAMState} {k1 k2 : ℕ} (h1 : ((step P E)^[k1] s).pc = L) (h2 : ((step P E)^[k2] s).pc = L) :
    k2 = k1 := by
  have key : ∀ a b : ℕ, ((step P E)^[a] s).pc = L → ((step P E)^[a + b] s).pc = L → b = 0 := by
    intro a b ha hb
    rw [Nat.add_comm, Function.iterate_add_apply, aw_post_pc hP _ ha b] at hb
    omega
  rcases Nat.lt_trichotomy k1 k2 with h | h | h
  · have := key k1 (k2 - k1) h1 (by rw [Nat.add_sub_cancel' h.le]; exact h2); omega
  · exact h.symm
  · have := key k2 (k1 - k2) h2 (by rw [Nat.add_sub_cancel' h.le]; exact h1); omega
theorem asm_recovers {G : EmuGen} {progs : List Program} {d0 d1 d2 : St} (hG : LenOK G)
    {E : RAMEnv} (hW : 8 ≤ E.W) {k : ℕ} (hk : k ≤ 2) (hmode : E.det dMode = k)
    {n M : ℕ} (T : ℝ) (y : Fin M → ZMod 2) (x : Fin n → ZMod 2)
    (hVB : E.det dVB % 2 ^ E.W + 1 < 2 ^ E.W) (hM : wordsOf E.W M < 2 ^ E.W)
    (htime : WP G progs E (pick k d0 d1 d2) (decStart E y) (fun c _ => (c : ℝ) + 64 ≤ T))
    (hcorr : WP G progs E (pick k d0 d1 d2) (decStart E y)
      (fun _ m' => OutputsSupport (outState m' (E.det dVB % 2 ^ E.W)) x)) :
    ∃ s' : RAMState, HaltsWithin (decProg G progs d0 d1 d2) E T (decoderStart E.W y []) s' ∧
      OutputsSupport s' x := by
  obtain ⟨hplace, hpost⟩ := aw_dec_place (progs := progs) hG d0 d1 d2
  obtain ⟨k1, hk1p, c0, hc0, hT⟩ :=
    aw_wp_sel hG hW hk hmode htime (decProg G progs d0 d1 d2) 0 (decoderStart E.W y []) hplace rfl rfl
  obtain ⟨k2, hk2p, c2, -, hcor⟩ :=
    aw_wp_sel hG hW hk hmode hcorr (decProg G progs d0 d1 d2) 0 (decoderStart E.W y []) hplace rfl rfl
  rw [Nat.zero_add] at hk1p hk2p
  have hk12 : k2 = k1 := aw_same_k hpost hk1p hk2p
  subst hk12
  have h8 : (2 : ℕ) ^ 8 ≤ 2 ^ E.W := Nat.pow_le_pow_right (by norm_num) hW
  obtain ⟨hp6, hm6, hr0, hr1⟩ := aw_post_run hW hpost _ hk1p
  obtain ⟨-, -, -, -, -, -, h6⟩ := aw_post_get hpost
  obtain ⟨-, hbd⟩ := aw_iter_bdd (decProg G progs d0 d1 d2) E _ (aw_dstart_bdd hW y hM).1
    (aw_dstart_bdd hW y hM).2 k2
  refine ⟨_, ⟨6 + k2, ?_, (Function.iterate_add_apply _ 6 k2 _), ?_⟩, ?_⟩
  · have : (k2 : ℝ) ≤ c0 + 10 := by exact_mod_cast hc0
    push_cast; linarith
  · simp only [Halted, hp6, h6]
  · refine aw_outputs ?_ ?_ hm6 hcor
    · rw [hr0, Nat.mod_eq_of_lt (hbd _)]
    · rw [hr1, Nat.mod_eq_of_lt hVB, Nat.mod_eq_of_lt (hbd _)]
theorem haltsWithin_floor {P : Program} {E : RAMEnv} {T T' : ℝ} {s s' : RAMState}
    (h : HaltsWithin P E T s s') (hT : T ≤ T') : HaltsWithin P E (⌊T'⌋₊ : ℝ) s s' := by
  obtain ⟨k, hk, h1, h2⟩ := h
  refine ⟨k, ?_, h1, h2⟩
  have hk' : (k : ℝ) ≤ T' := le_trans hk hT
  exact_mod_cast Nat.le_floor hk'
theorem togglesWithin_floor {P : Program} {E : RAMEnv} {n M : ℕ}
    {H : (Fin n → ZMod 2) →ₗ[ZMod 2] (Fin M → ZMod 2)} {T : ℝ}
    (h : TogglesWithin P E H T) : TogglesWithin P E H (⌊T⌋₊ : ℝ) := by
  intro y i
  obtain ⟨s', h1, h2⟩ := h y i
  exact ⟨s', haltsWithin_floor h1 le_rfl, h2⟩
theorem colWeight_mono {n M : ℕ} {H : (Fin n → ZMod 2) →ₗ[ZMod 2] (Fin M → ZMod 2)} {a a' : ℝ}
    (h : ColumnWeightLE H a) (ha : a ≤ a') : ColumnWeightLE H a' :=
  fun i => le_trans (h i) ha
theorem aw_haltsWithin_mono {P : Program} {E : RAMEnv} {T T' : ℝ} {s s' : RAMState}
    (h : HaltsWithin P E T s s') (hT : T ≤ T') : HaltsWithin P E T' s s' := by
  obtain ⟨k, hk, h1, h2⟩ := h
  exact ⟨k, le_trans hk hT, h1, h2⟩
theorem aw_togglesWithin_mono {P : Program} {E : RAMEnv} {n M : ℕ}
    {H : (Fin n → ZMod 2) →ₗ[ZMod 2] (Fin M → ZMod 2)} {T T' : ℝ}
    (h : TogglesWithin P E H T) (hT : T ≤ T') : TogglesWithin P E H T' := by
  intro y i
  obtain ⟨s', h1, h2⟩ := h y i
  exact ⟨s', aw_haltsWithin_mono h1 hT, h2⟩
theorem aw_one_le_lg {n : ℕ} (hn : 2 ≤ n) : 1 ≤ lg n := by
  unfold lg
  have h2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  calc (1 : ℝ) = Real.logb 2 2 := (Real.logb_self_eq_one (by norm_num)).symm
    _ ≤ Real.logb 2 n := Real.logb_le_logb_of_le (by norm_num) (by norm_num) h2
theorem concl_mono {pU pD : Program} {cW Cl Cu Cd cW' Cl' Cu' Cd' : ℝ} {pl pu pl' pu' : ℕ}
    {n d : ℕ} {ε : ℝ} (h : Concl pU pD cW Cl Cu Cd pl pu n d ε) (hn : 2 ≤ n)
    (hCl : 0 ≤ Cl) (hCu : 0 ≤ Cu) (hCd : 0 ≤ Cd)
    (h1 : cW ≤ cW') (h2 : Cl ≤ Cl') (h3 : Cu ≤ Cu') (h4 : Cd ≤ Cd') (h5 : pl ≤ pl')
    (h6 : pu ≤ pu') : Concl pU pD cW' Cl' Cu' Cd' pl' pu' n d ε := by
  unfold Concl at h ⊢
  obtain ⟨W, M, spec, det, H, hWo, hF, hwo, hM, hcw, htog, hdec, hrec⟩ := h
  have hl := aw_one_le_lg hn
  have hl0 : (0 : ℝ) ≤ lg n := by linarith
  have hpl : lg n ^ pl ≤ lg n ^ pl' := pow_le_pow_right₀ hl h5
  have hpu : lg n ^ pu ≤ lg n ^ pu' := pow_le_pow_right₀ hl h6
  have hU : Cu * lg n ^ pu ≤ Cu' * lg n ^ pu' :=
    mul_le_mul h3 hpu (by positivity) (le_trans hCu h3)
  have hD : Cd * (d : ℝ) * Real.exp (Cd * lg (lg n) ^ 2) ≤
      Cd' * (d : ℝ) * Real.exp (Cd' * lg (lg n) ^ 2) := by
    have hsq : 0 ≤ lg (lg n) ^ 2 := sq_nonneg _
    have he : Real.exp (Cd * lg (lg n) ^ 2) ≤ Real.exp (Cd' * lg (lg n) ^ 2) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right h4 hsq)
    have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
    exact mul_le_mul (mul_le_mul_of_nonneg_right h4 hd0) he (Real.exp_pos _).le
      (mul_nonneg (le_trans hCd h4) hd0)
  refine ⟨W, M, spec, det, H, ⟨hWo.1, hWo.2.1, le_trans hWo.2.2
    (mul_le_mul_of_nonneg_right h1 hl0)⟩, hF, hwo, ?_, fun r => colWeight_mono (hcw r) hU,
    fun r => aw_togglesWithin_mono (htog r) hU, ?_, ?_⟩
  · refine le_trans hM ?_
    have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
    have hlam : (0 : ℝ) ≤ (⌈lg (1 / ε)⌉₊ : ℕ) := Nat.cast_nonneg _
    have a1 : Cl * (d : ℝ) ≤ Cl' * d := mul_le_mul_of_nonneg_right h2 hd0
    have a2 : Cl * ((⌈lg (1 / ε)⌉₊ : ℕ) : ℝ) * lg n ^ pl ≤
        Cl' * ((⌈lg (1 / ε)⌉₊ : ℕ) : ℝ) * lg n ^ pl' :=
      mul_le_mul (mul_le_mul_of_nonneg_right h2 hlam) hpl (by positivity)
        (mul_nonneg (le_trans hCl h2) hlam)
    linarith
  · intro r y
    obtain ⟨s', hs'⟩ := hdec r y
    exact ⟨s', aw_haltsWithin_mono hs' hD⟩
  · intro x hx
    refine le_trans (hrec x hx) (prU_mono ?_)
    rintro r ⟨s', hh, ho⟩
    exact ⟨s', aw_haltsWithin_mono hh hD, ho⟩
end LinearSetReconciliation327.Main.Z
end

section
open Finset
namespace LinearSetReconciliation327.Main.Z
open LinearSetReconciliation327.Main
variable {F : Type} [Field F] [Fintype F] [Algebra (ZMod 2) F]
theorem linOfCols_single {n M : ℕ} (c : Fin n → Fin M → ZMod 2) (i : Fin n) :
    linOfCols c (Pi.single i 1) = c i := by
  show ∑ j, (Pi.single i 1 : Fin n → ZMod 2) j • c j = c i
  rw [Finset.sum_eq_single i (fun j _ hj => by simp [hj]) (by simp)]
  simp
theorem linOfCols_apply_alp {n M : ℕ} (c : Fin n → Fin M → ZMod 2) (x : Fin n → ZMod 2) (p : Fin M) :
    linOfCols c x p = ∑ i, x i * c i p := by
  show (∑ i, x i • c i) p = _
  rw [Finset.sum_apply]
  rfl
theorem boOf_add_le_alp {L : ℕ} (Ms : Fin L → ℕ) (s : Fin L) (u : ℕ) (hu : s.val < u) :
    boOf Ms s.val + Ms s ≤ boOf Ms u := by
  unfold boOf
  have e : Ms s = ∑ t : Fin L, if t = s then Ms t else 0 := by simp
  rw [e, ← sum_add_distrib]
  apply sum_le_sum
  intro t _
  by_cases h2 : t = s
  · subst h2; simp [hu]
  · have : t.val ≠ s.val := fun e => h2 (Fin.ext e)
    rw [if_neg h2]
    split_ifs <;> omega
theorem blocks_eq_alp {L : ℕ} (Ms : Fin L → ℕ) (s t : Fin L) (p : ℕ)
    (hs : boOf Ms s.val ≤ p ∧ p < boOf Ms s.val + Ms s)
    (ht : boOf Ms t.val ≤ p ∧ p < boOf Ms t.val + Ms t) : s = t := by
  rcases lt_trichotomy s.val t.val with h | h | h
  · have := boOf_add_le_alp Ms s t.val h; omega
  · exact Fin.ext h
  · have := boOf_add_le_alp Ms t s.val h; omega
noncomputable def uVecAlp (D : M2 F) (i : Fin D.P.n) (s : Fin D.P.ell) : Fin D.P.d → ZMod 2 :=
  fun j => if (D.lr.1 i).val % D.P.d = j.val then
    D.unitBit j.val ((D.lr.1 i).val / D.P.d) (s.val / D.P.w) (s.val % D.P.w) else 0
theorem uVecAlp_eq (D : M2 F) (i : Fin D.P.n) (s : Fin D.P.ell) :
    (if hj : (D.lr.1 i).val % D.P.d < D.P.d then
      (if D.unitBit ((D.lr.1 i).val % D.P.d) ((D.lr.1 i).val / D.P.d) (s.val / D.P.w)
          (s.val % D.P.w) = 1 then Pi.single (⟨(D.lr.1 i).val % D.P.d, hj⟩ : Fin D.P.d) 1 else 0)
      else 0) = uVecAlp D i s := by
  funext j
  unfold uVecAlp
  by_cases hj : (D.lr.1 i).val % D.P.d < D.P.d
  · rw [dif_pos hj]
    by_cases he : (D.lr.1 i).val % D.P.d = j.val
    · rw [if_pos he]
      have ej : (⟨(D.lr.1 i).val % D.P.d, hj⟩ : Fin D.P.d) = j := Fin.ext he
      rw [← he]
      rcases zmod2_cases (D.unitBit ((D.lr.1 i).val % D.P.d) ((D.lr.1 i).val / D.P.d)
          (s.val / D.P.w) (s.val % D.P.w)) with h0 | h1
      · rw [h0, if_neg zero_ne_one]
        rfl
      · rw [h1, if_pos rfl, ej]
        simp
    · rw [if_neg he]
      split_ifs
      · have : (⟨(D.lr.1 i).val % D.P.d, hj⟩ : Fin D.P.d) ≠ j := fun e => he (congrArg Fin.val e)
        simp [Ne.symm this]
      · rfl
  · exact absurd (Nat.mod_lt _ (by have := j.isLt; omega)) hj
theorem togDelta_block_alp (D : M2 F) (i : Fin D.P.n) (s : Fin D.P.ell) (p : Fin D.Mtot)
    (hp : boOf D.Ms s.val ≤ p.val ∧ p.val < boOf D.Ms s.val + D.Ms s) :
    D.togDelta i p = D.Hs s (uVecAlp D i s) ⟨p.val - boOf D.Ms s.val, by omega⟩ := by
  have hcr : ¬ D.boCR ≤ p.val := by
    have := boOf_add_le_alp D.Ms s D.P.ell s.isLt
    have e : D.boCR = boOf D.Ms D.P.ell := rfl
    omega
  unfold M2.togDelta
  dsimp only
  rw [dif_neg hcr, add_zero]
  rw [Finset.sum_eq_single s]
  · rw [dif_pos hp, uVecAlp_eq]
  · intro t _ hts
    rw [dif_neg]
    intro ht
    exact hts (blocks_eq_alp D.Ms t s p.val ht hp)
  · intro h; exact absurd (Finset.mem_univ s) h
theorem togDelta_cr_alp (D : M2 F) (i : Fin D.P.n) (p : Fin D.Mtot) (hp : D.boCR ≤ p.val) :
    D.togDelta i p = D.Hcr (Pi.single i 1) ⟨p.val - D.boCR, by
      have := p.isLt; have h2 : D.Mtot = D.boCR + D.R := rfl; omega⟩ := by
  unfold M2.togDelta
  dsimp only
  rw [dif_pos hp]
  rw [Finset.sum_eq_zero, zero_add]
  intro t _
  rw [dif_neg]
  intro ht
  have := boOf_add_le_alp D.Ms t D.P.ell t.isLt
  have e : D.boCR = boOf D.Ms D.P.ell := rfl
  omega
theorem unitBit_eq_alp (D : M2 F) (j : Fin D.P.d) (v : ℕ) (s : Fin D.P.ell) :
    D.unitBit j.val v (s.val / D.P.w) (s.val % D.P.w) =
      D.b.repr (((D.lr.2 j (D.P.wordIdx s) : Fˣ) : F) *
        D.ι v ^ (2 * (D.P.wordIdx s).val + 1)) (D.P.bitIdx s) := by
  unfold M2.unitBit
  rw [dif_pos ⟨j.isLt, (D.P.wordIdx s).isLt⟩]
  have h := enc_bit D.b (((D.lr.2 j (D.P.wordIdx s) : Fˣ) : F) *
        D.ι v ^ (2 * (D.P.wordIdx s).val + 1)) (D.P.bitIdx s)
  have h' : encF D.b (((D.lr.2 j (D.P.wordIdx s) : Fˣ) : F) *
        D.ι v ^ (2 * (D.P.wordIdx s).val + 1)) / 2 ^ (s.val % D.P.w) % 2 =
      (D.b.repr (((D.lr.2 j (D.P.wordIdx s) : Fˣ) : F) *
        D.ι v ^ (2 * (D.P.wordIdx s).val + 1)) (D.P.bitIdx s)).val := h
  exact (congrArg (fun m : ℕ => (m : ZMod 2)) h').trans (ZMod.natCast_zmod_val _)
theorem nat_eq_of_div_mod_alp {u v d : ℕ} (h1 : u / d = v / d) (h2 : u % d = v % d) : u = v := by
  rw [← Nat.div_add_mod u d, ← Nat.div_add_mod v d, h1, h2]
theorem colVec_eq_sum_alp (D : M2 F) (x : Finset ℕ) (s : Fin D.P.ell) :
    D.colVec x s = ∑ i : Fin D.P.n, vecOf D.P.n x i • uVecAlp D i s := by
  funext j
  rw [Finset.sum_apply]
  simp only [Pi.smul_apply, smul_eq_mul]
  show D.b.repr (((D.lr.2 j (D.P.wordIdx s) : Fˣ) : F) *
      TopParams.power D.ι (2 * (D.P.wordIdx s).val + 1)
        (rowImage D.P.n D.P.d D.lr.1 j.val x)) (D.P.bitIdx s) = _
  unfold TopParams.power rowImage
  rw [Finset.sum_image]
  · rw [Finset.mul_sum, map_sum, Finsupp.finsetSum_apply, Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold vecOf uVecAlp
    by_cases hx : i.val ∈ x
    · by_cases hj : (D.lr.1 i).val % D.P.d = j.val
      · rw [if_pos ⟨hx, hj⟩, if_pos hx, if_pos hj, one_mul, unitBit_eq_alp]
        rfl
      · rw [if_neg (fun h => hj h.2), if_neg hj, mul_zero]
    · rw [if_neg (fun h => hx h.1), if_neg hx, zero_mul]
  · intro i hi i' hi' he
    rw [Finset.coe_filter] at hi hi'
    have h1 := hi.2.2
    have h2 := hi'.2.2
    have he' : (D.lr.1 i).val / D.P.d = (D.lr.1 i').val / D.P.d := he
    have hv : (D.lr.1 i).val = (D.lr.1 i').val := nat_eq_of_div_mod_alp he' (h1.trans h2.symm)
    exact D.lr.1.injective (Fin.ext hv)
theorem blockOf_child (D : M2 F) (x : Finset ℕ) (s : Fin D.P.ell) :
    blockOf (linOfCols D.togDelta (vecOf D.P.n x)) (boOf D.Ms s.val) (D.Ms s) =
      D.Hs s (D.colVec x s) := by
  funext q
  have hq : boOf D.Ms s.val + q.val < D.Mtot := by
    have := boOf_add_le_alp D.Ms s D.P.ell s.isLt
    have e : D.Mtot = boOf D.Ms D.P.ell + D.R := rfl
    have := q.isLt
    omega
  unfold blockOf
  rw [dif_pos hq, linOfCols_apply_alp, colVec_eq_sum_alp, map_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [togDelta_block_alp D i s ⟨boOf D.Ms s.val + q.val, hq⟩ ⟨by simp, by simp⟩, map_smul,
    Pi.smul_apply, smul_eq_mul]
  congr 1
  exact congrArg _ (Fin.ext (by simp))
theorem blockOf_cr (D : M2 F) (x : Finset ℕ) :
    blockOf (linOfCols D.togDelta (vecOf D.P.n x)) D.boCR D.R = D.Hcr (vecOf D.P.n x) := by
  funext q
  have hq : D.boCR + q.val < D.Mtot := by
    have e : D.Mtot = D.boCR + D.R := rfl
    have := q.isLt
    omega
  have hx : vecOf D.P.n x = ∑ i : Fin D.P.n, vecOf D.P.n x i • (Pi.single i 1 : Fin D.P.n → ZMod 2) := by
    funext j
    rw [Finset.sum_apply]
    simp [Pi.single_apply]
  unfold blockOf
  rw [dif_pos hq, linOfCols_apply_alp]
  conv_rhs => rw [hx]
  rw [map_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [togDelta_cr_alp D i ⟨D.boCR + q.val, hq⟩ (by simp), map_smul, Pi.smul_apply, smul_eq_mul]
  congr 1
  exact congrArg _ (Fin.ext (by simp))
theorem uVecAlp_cases (D : M2 F) (i : Fin D.P.n) (s : Fin D.P.ell) :
    uVecAlp D i s = 0 ∨ ∃ j : Fin D.P.d, uVecAlp D i s = Pi.single j 1 := by
  rw [← uVecAlp_eq]
  split_ifs with h1 h2
  · exact Or.inr ⟨_, rfl⟩
  · exact Or.inl rfl
  · exact Or.inl rfl
theorem card_Hs_uVec_le_alp (D : M2 F) (a : ℝ) (ha : 0 ≤ a) (hs : ∀ s, ColumnWeightLE (D.Hs s) a)
    (i : Fin D.P.n) (s : Fin D.P.ell) :
    ((univ.filter fun q : Fin (D.Ms s) => D.Hs s (uVecAlp D i s) q = 1).card : ℝ) ≤ a := by
  rcases uVecAlp_cases D i s with h | ⟨j, h⟩
  · rw [h, map_zero]
    have e : (univ.filter fun q : Fin (D.Ms s) => (0 : Fin (D.Ms s) → ZMod 2) q = 1) = ∅ := by
      apply Finset.filter_false_of_mem
      intro q _
      exact zero_ne_one
    rw [e, Finset.card_empty, Nat.cast_zero]
    exact ha
  · rw [h]
    exact hs s j
theorem colWeight_lin (D : M2 F) (a c : ℝ) (ha : 0 ≤ a)
    (hs : ∀ s, ColumnWeightLE (D.Hs s) a) (hc : ColumnWeightLE D.Hcr c) :
    ColumnWeightLE (linOfCols D.togDelta) ((D.P.ell : ℝ) * a + c) := by
  intro i
  rw [linOfCols_single]
  let S : Fin D.P.ell → Finset ℕ := fun s =>
    (univ.filter fun q : Fin (D.Ms s) => D.Hs s (uVecAlp D i s) q = 1).image
      fun q => boOf D.Ms s.val + q.val
  let T : Finset ℕ := (univ.filter fun q : Fin D.R => D.Hcr (Pi.single i 1) q = 1).image
      fun q => D.boCR + q.val
  have hsub : (univ.filter fun p : Fin D.Mtot => D.togDelta i p = 1).image Fin.val ⊆
      (univ.biUnion S) ∪ T := by
    intro v hv
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hv
    have hp1 : D.togDelta i p = 1 := (Finset.mem_filter.mp hp).2
    by_cases hcr : D.boCR ≤ p.val
    · apply Finset.mem_union_right
      rw [togDelta_cr_alp D i p hcr] at hp1
      refine Finset.mem_image.mpr ⟨⟨p.val - D.boCR, by
        have := p.isLt; have e : D.Mtot = D.boCR + D.R := rfl; omega⟩,
        Finset.mem_filter.mpr ⟨mem_univ _, hp1⟩, ?_⟩
      show D.boCR + (p.val - D.boCR) = p.val
      omega
    · apply Finset.mem_union_left
      have hsum : (∑ s : Fin D.P.ell, if h : boOf D.Ms s.val ≤ p.val ∧
            p.val < boOf D.Ms s.val + D.Ms s then
          D.Hs s (if hj : (D.lr.1 i).val % D.P.d < D.P.d then
            (if D.unitBit ((D.lr.1 i).val % D.P.d) ((D.lr.1 i).val / D.P.d) (s.val / D.P.w)
                (s.val % D.P.w) = 1 then
              Pi.single (⟨(D.lr.1 i).val % D.P.d, hj⟩ : Fin D.P.d) 1 else 0) else 0)
            ⟨p.val - boOf D.Ms s.val, by have := h.2; omega⟩
          else 0) ≠ 0 := by
        intro h0
        unfold M2.togDelta at hp1
        dsimp only at hp1
        rw [dif_neg hcr, add_zero, h0] at hp1
        exact zero_ne_one hp1
      obtain ⟨t, _, ht⟩ := Finset.exists_ne_zero_of_sum_ne_zero hsum
      by_cases hb : boOf D.Ms t.val ≤ p.val ∧ p.val < boOf D.Ms t.val + D.Ms t
      · rw [togDelta_block_alp D i t p hb] at hp1
        refine Finset.mem_biUnion.mpr ⟨t, mem_univ _, Finset.mem_image.mpr
          ⟨⟨p.val - boOf D.Ms t.val, by omega⟩, Finset.mem_filter.mpr ⟨mem_univ _, hp1⟩, ?_⟩⟩
        show boOf D.Ms t.val + (p.val - boOf D.Ms t.val) = p.val
        omega
      · rw [dif_neg hb] at ht
        exact absurd rfl ht
  have hcard : (univ.filter fun p : Fin D.Mtot => D.togDelta i p = 1).card ≤
      ∑ s, (univ.filter fun q : Fin (D.Ms s) => D.Hs s (uVecAlp D i s) q = 1).card +
        (univ.filter fun q : Fin D.R => D.Hcr (Pi.single i 1) q = 1).card := by
    rw [← Finset.card_image_of_injective _ Fin.val_injective]
    refine le_trans (Finset.card_le_card hsub) (le_trans (Finset.card_union_le _ _) ?_)
    refine add_le_add (le_trans Finset.card_biUnion_le (Finset.sum_le_sum fun s _ => ?_))
      Finset.card_image_le
    exact Finset.card_image_le
  have hcard' : ((univ.filter fun p : Fin D.Mtot => D.togDelta i p = 1).card : ℝ) ≤
      ∑ s, ((univ.filter fun q : Fin (D.Ms s) => D.Hs s (uVecAlp D i s) q = 1).card : ℝ) +
        ((univ.filter fun q : Fin D.R => D.Hcr (Pi.single i 1) q = 1).card : ℝ) := by
    exact_mod_cast hcard
  refine le_trans hcard' (add_le_add ?_ (hc i))
  calc ∑ s, ((univ.filter fun q : Fin (D.Ms s) => D.Hs s (uVecAlp D i s) q = 1).card : ℝ)
      ≤ ∑ _s : Fin D.P.ell, a := Finset.sum_le_sum fun s _ => card_Hs_uVec_le_alp D a ha hs i s
    _ = (D.P.ell : ℝ) * a := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
end LinearSetReconciliation327.Main.Z
end

section
open Finset
namespace LinearSetReconciliation327.Main.Z
open LinearSetReconciliation327.Main
variable {F : Type} [Field F] [Fintype F] [Algebra (ZMod 2) F]
theorem hintL_mem_iff (P : TopParams) (b : Module.Basis (Fin P.w) (ZMod 2) F) (ι : ℕ → F)
    (lr : (P.scheme b ι).LocalSeed) (x : Finset ℕ) (s : Fin P.ell) (j : Fin P.d) :
    j.val ∈ hintL P b ι lr x s ↔ (P.scheme b ι).exactPred lr x ∅ s j = none := by
  unfold hintL
  rw [List.mem_map]
  constructor
  · rintro ⟨i, hi, hij⟩
    have e : i = j := Fin.ext hij
    subst e
    exact of_decide_eq_true (List.mem_filter.mp hi).2
  · intro h
    exact ⟨j, List.mem_filter.mpr ⟨List.mem_finRange _, decide_eq_true h⟩, rfl⟩
theorem hintL_length (P : TopParams) (b : Module.Basis (Fin P.w) (ZMod 2) F) (ι : ℕ → F)
    (lr : (P.scheme b ι).LocalSeed) (x : Finset ℕ) (s : Fin P.ell) :
    (hintL P b ι lr x s).length = (P.scheme b ι).U lr x ∅ s := by
  unfold hintL RowScheme.U
  rw [List.length_map]
  have hnd : ((List.finRange P.d).filter fun j =>
      decide ((P.scheme b ι).exactPred lr x ∅ s j = none)).Nodup :=
    (List.nodup_finRange P.d).filter _
  rw [← List.toFinset_card_of_nodup hnd]
  congr 1
  ext j
  rw [List.mem_toFinset, Finset.mem_filter]
  exact ⟨fun h => ⟨Finset.mem_univ _, of_decide_eq_true (List.mem_filter.mp h).2⟩,
    fun h => List.mem_filter.mpr ⟨List.mem_finRange _, decide_eq_true h.2⟩⟩
theorem hintL_nodup (P : TopParams) (b : Module.Basis (Fin P.w) (ZMod 2) F) (ι : ℕ → F)
    (lr : (P.scheme b ι).LocalSeed) (x : Finset ℕ) (s : Fin P.ell) :
    (hintL P b ι lr x s).Nodup := by
  unfold hintL
  exact ((List.nodup_finRange P.d).filter _).map Fin.val_injective
theorem hintL_lt (P : TopParams) (b : Module.Basis (Fin P.w) (ZMod 2) F) (ι : ℕ → F)
    (lr : (P.scheme b ι).LocalSeed) (x : Finset ℕ) (s : Fin P.ell) :
    ∀ v ∈ hintL P b ι lr x s, v < P.d := by
  intro v hv
  unfold hintL at hv
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp hv
  exact i.isLt
theorem mem_rowsWhere_alp (sch : RowScheme) (Q : Fin sch.m → Prop) (v : ℕ) :
    v ∈ sch.rowsWhere Q ↔ ∃ h : v < sch.m, Q ⟨v, h⟩ := by
  unfold RowScheme.rowsWhere
  simp only [mem_image, mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨i, hi, rfl⟩; exact ⟨i.isLt, hi⟩
  · rintro ⟨h, hp⟩; exact ⟨⟨v, h⟩, hp, rfl⟩
theorem outside_le_V (P : TopParams) (b : Module.Basis (Fin P.w) (ZMod 2) F) (ι : ℕ → F)
    (lr : (P.scheme b ι).LocalSeed) (x : Finset ℕ) (s : Fin P.ell) :
    (univ.filter fun i : Fin P.d =>
        vecOf P.d ((P.scheme b ι).exactChildInput lr x ∅ s) i = 1 ∧
          i.val ∉ hintL P b ι lr x s).card ≤ (P.scheme b ι).V lr x ∅ s := by
  have hV : (P.scheme b ι).V lr x ∅ s = (univ.filter fun j : Fin P.d =>
      ∃ c, (P.scheme b ι).exactPred lr x ∅ s j = some c ∧
        c ≠ (P.scheme b ι).code j (lr.2 j) ((P.scheme b ι).rowOf lr x j) s).card := by
    unfold RowScheme.V
    congr
  rw [hV]
  apply Finset.card_le_card
  intro i hi
  rw [Finset.mem_filter] at hi
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
  obtain ⟨_, h1, h2⟩ := hi
  have hne : (P.scheme b ι).exactPred lr x ∅ s i ≠ none := fun h =>
    h2 ((hintL_mem_iff P b ι lr x s i).mpr h)
  obtain ⟨c, hc⟩ := Option.ne_none_iff_exists'.mp hne
  refine ⟨c, hc, ?_⟩
  intro hcode
  unfold vecOf at h1
  have hmem : i.val ∈ (P.scheme b ι).exactChildInput lr x ∅ s := by
    by_contra hn
    rw [if_neg hn] at h1
    exact zero_ne_one h1
  unfold RowScheme.exactChildInput at hmem
  rw [Finset.mem_symmDiff] at hmem
  have hcol : i.val ∈ (P.scheme b ι).column lr x s ↔
      (P.scheme b ι).code i (lr.2 i) ((P.scheme b ι).rowOf lr x i) s = 1 := by
    unfold RowScheme.column
    rw [mem_rowsWhere_alp]
    exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨i.isLt, h⟩⟩
  have hP : i.val ∈ (P.scheme b ι).exactP lr x ∅ s ↔ c = 1 := by
    unfold RowScheme.exactP
    rw [mem_rowsWhere_alp]
    constructor
    · rintro ⟨_, h⟩
      have h' : (P.scheme b ι).exactPred lr x ∅ s i = some 1 := h
      rw [hc] at h'
      exact Option.some_injective _ h'
    · intro h
      exact ⟨i.isLt, by rw [← h]; exact hc⟩
  rw [hcol, hP, ← hcode] at hmem
  rcases hmem with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;> exact h4 h3
theorem vecOf_suppN {N : ℕ} (x : Fin N → ZMod 2) : vecOf N (suppN x) = x := by
  funext i
  unfold vecOf
  by_cases h : x i = 1
  · rw [if_pos ((mem_suppN x i).mpr h), h]
  · rw [if_neg (fun h' => h ((mem_suppN x i).mp h'))]
    rcases zmod2_cases (x i) with h0 | h0
    · exact h0.symm
    · exact absurd h0 h
theorem card_vecOf_le (N : ℕ) (S : Finset ℕ) :
    (univ.filter fun i : Fin N => vecOf N S i = 1).card ≤ S.card := by
  calc (univ.filter fun i : Fin N => vecOf N S i = 1).card
      = ((univ.filter fun i : Fin N => vecOf N S i = 1).image Fin.val).card :=
        (Finset.card_image_of_injective _ Fin.val_injective).symm
    _ ≤ S.card := by
        apply Finset.card_le_card
        intro v hv
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hv
        have hi' := (Finset.mem_filter.mp hi).2
        unfold vecOf at hi'
        by_contra hn
        rw [if_neg hn] at hi'
        exact zero_ne_one hi'
theorem good_prob {β : Type} [Fintype β] [Nonempty β] {ℓ lam lamStar : ℕ} {ε : ℝ}
    (hε : 0 < ε) (hlam : lam = ⌈lg (1 / ε)⌉₊) (hℓ : 1 ≤ ℓ)
    (harith : ((2 * ℓ + 2 : ℕ) : ℝ) * ((2 : ℝ) ^ lamStar)⁻¹ ≤ ((2 : ℝ) ^ (lam + 1))⁻¹)
    (BadU BadV : Fin ℓ → β → Prop) (BadZ : β → Prop) (ChildFail : Fin ℓ → β → Prop)
    (hU : ∀ s, prU (BadU s) ≤ ((2 : ℝ) ^ lamStar)⁻¹)
    (hV : ∀ s, prU (BadV s) ≤ ((2 : ℝ) ^ lamStar)⁻¹)
    (hZ : prU BadZ ≤ ((2 : ℝ) ^ lamStar)⁻¹)
    (hC : ∀ s, prU (fun r => (¬ BadU s r ∧ ¬ BadV s r) ∧ ChildFail s r) ≤
      ((2 : ℝ) ^ (lam + ℓ + 1))⁻¹)
    (Good : β → Prop)
    (hGood : ∀ r, (∀ s, ¬ BadU s r) → (∀ s, ¬ BadV s r) → ¬ BadZ r → (∀ s, ¬ ChildFail s r) →
      Good r) :
    1 - ε ≤ prU Good := by
  let Init : Fin (2 * ℓ + 1) → β → Prop := fun i r =>
    if h : i.val < ℓ then BadU ⟨i.val, h⟩ r
    else if h2 : i.val < 2 * ℓ then BadV ⟨i.val - ℓ, by omega⟩ r else BadZ r
  have hInit : ∀ i, prU (Init i) ≤ ((2 : ℝ) ^ lamStar)⁻¹ := by
    intro i
    by_cases h : i.val < ℓ
    · have e : Init i = BadU ⟨i.val, h⟩ := by funext r; exact dif_pos h
      rw [e]; exact hU _
    · by_cases h2 : i.val < 2 * ℓ
      · have e : Init i = BadV ⟨i.val - ℓ, by omega⟩ := by
          funext r; show (if h : i.val < ℓ then _ else _) = _
          rw [dif_neg h, dif_pos h2]
        rw [e]; exact hV _
      · have e : Init i = BadZ := by
          funext r; show (if h : i.val < ℓ then _ else _) = _
          rw [dif_neg h, dif_neg h2]
        rw [e]; exact hZ
  have hℓpos : (0 : ℝ) < (ℓ : ℝ) := by exact_mod_cast hℓ
  have hChild : ∀ s, prU (fun r => (¬ BadU s r ∧ ¬ BadV s r) ∧ ChildFail s r) ≤
      ((2 : ℝ) ^ (lam + 1))⁻¹ / (ℓ : ℝ) := by
    intro s
    refine le_trans (hC s) ?_
    have hl2 : (ℓ : ℝ) ≤ (2 : ℝ) ^ ℓ := by
      have := Nat.lt_two_pow_self (n := ℓ)
      exact_mod_cast this.le
    rw [le_div_iff₀ hℓpos]
    have e : (2 : ℝ) ^ (lam + ℓ + 1) = (2 : ℝ) ^ (lam + 1) * 2 ^ ℓ := by
      rw [← pow_add]; congr 1; omega
    rw [e, mul_inv]
    calc ((2 : ℝ) ^ (lam + 1))⁻¹ * ((2 : ℝ) ^ ℓ)⁻¹ * (ℓ : ℝ)
        ≤ ((2 : ℝ) ^ (lam + 1))⁻¹ * ((2 : ℝ) ^ ℓ)⁻¹ * (2 : ℝ) ^ ℓ :=
          mul_le_mul_of_nonneg_left hl2 (by positivity)
      _ = ((2 : ℝ) ^ (lam + 1))⁻¹ := by field_simp
  refine recovery_bound_of_child_bounds hlam hε harith Good
    (fun s r => (¬ BadU s r ∧ ¬ BadV s r) ∧ ChildFail s r) Init hChild hInit ?_
  intro r hr
  by_contra hno
  push Not at hno
  obtain ⟨hI, hCh⟩ := hno
  apply hr
  apply hGood r
  · intro s hs
    apply hI ⟨s.val, by omega⟩
    show (if h : s.val < ℓ then _ else _)
    rw [dif_pos s.isLt]; exact hs
  · intro s hs
    apply hI ⟨s.val + ℓ, by omega⟩
    show (if h : s.val + ℓ < ℓ then _ else _)
    rw [dif_neg (show ¬ (s.val + ℓ < ℓ) by omega), dif_pos (show s.val + ℓ < 2 * ℓ by omega)]
    have e : (⟨s.val + ℓ - ℓ, by omega⟩ : Fin ℓ) = s := Fin.ext (by simp)
    rw [e]; exact hs
  · intro hs
    apply hI ⟨2 * ℓ, by omega⟩
    show (if h : 2 * ℓ < ℓ then _ else _)
    rw [dif_neg (show ¬ (2 * ℓ < ℓ) by omega), dif_neg (show ¬ (2 * ℓ < 2 * ℓ) by omega)]; exact hs
  · intro s hs
    refine hCh s ⟨?_, ?_⟩ hs
    · intro hb
      apply hI ⟨s.val, by omega⟩
      show (if h : s.val < ℓ then _ else _)
      rw [dif_pos s.isLt]; exact hb
    · intro hb
      apply hI ⟨s.val + ℓ, by omega⟩
      show (if h : s.val + ℓ < ℓ then _ else _)
      rw [dif_neg (show ¬ (s.val + ℓ < ℓ) by omega), dif_pos (show s.val + ℓ < 2 * ℓ by omega)]
      have e : (⟨s.val + ℓ - ℓ, by omega⟩ : Fin ℓ) = s := Fin.ext (by simp)
      rw [e]; exact hb
end LinearSetReconciliation327.Main.Z
end



-- Prove2me | Definitions.hex_b8.hex_01.Def_HRC_IMPL10
-- name    : HRC_IMPL10
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-29T20:06:52.144965+00:00
-- url     : https://prove2.me/theorems/b80168d2-ab51-56cd-9459-eccceb635033
-- title:
--   Hypergraph recovery library, part IMPL10 (IMPL)
-- statement:
--   Part `HRC_IMPL10` of the Lean library behind the formalization of the main theorem (Theorem 1.1) of *Hypergraph Recovery from Anonymous Projection Streams* (Zhang, Chen, Shen; STOC 2027). The library implements the paper's linear sketches and decoders as explicit, computable algorithms on lists, bits and naturals, and proves their correctness, resource bounds and success probabilities. This file contains only definitions and fully proved lemmas (no axioms, no `sorry`).
--
--   Modules contained in this part, in dependency order (each in its own `section`):
--
--   - `Solutions.IMPL.SYN.TrCertB`: IMPL/SYN/TrCertB — certificate of the raw root finder `rRootsTrG`
--
--   It builds on the parts `HRC_IMPL7`.
-- source:
--   Zhang–Chen–Shen, Hypergraph Recovery from Anonymous Projection Streams, STOC 2027 #167, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/167.pdf;

import Definitions.hex_83.hex_52.Def_HRC_IMPL7

section
set_option linter.dupNamespace false
set_option linter.unusedSectionVars false
namespace HypRecov.IMPL.SYN
open Turing.MultiTapeTM HypRecov.LS HypRecov.IMPL UFam FOps
variable {U : UFam} {γ : Type} {sz : γ → ℕ} {encIn : γ ↪ List Bool} {par : γ → U.Par}
theorem PL.add'' {a b : γ → ℕ} (ha : PL sz a encIn Turing.MultiTapeTM.encNat) (hb : PL sz b encIn Turing.MultiTapeTM.encNat) :
    PL sz (fun x => a x + b x) encIn Turing.MultiTapeTM.encNat := PL.ls₂ LS.natAdd ha hb
theorem PL.mul'' {a b : γ → ℕ} (ha : PL sz a encIn Turing.MultiTapeTM.encNat) (hb : PL sz b encIn Turing.MultiTapeTM.encNat) :
    PL sz (fun x => a x * b x) encIn Turing.MultiTapeTM.encNat := PL.ls₂ LS.natMul ha hb
theorem PL.natEq'' {a b : γ → ℕ} (ha : PL sz a encIn Turing.MultiTapeTM.encNat) (hb : PL sz b encIn Turing.MultiTapeTM.encNat) :
    PL sz (fun x => decide (a x = b x)) encIn encBool := PL.ls₂ LS.natEq ha hb
theorem PL.natLe'' {a b : γ → ℕ} (ha : PL sz a encIn Turing.MultiTapeTM.encNat) (hb : PL sz b encIn Turing.MultiTapeTM.encNat) :
    PL sz (fun x => decide (a x ≤ b x)) encIn encBool := PL.ls₂ LS.natLe ha hb
theorem PL.and'' {a b : γ → Bool} (ha : PL sz a encIn encBool) (hb : PL sz b encIn encBool) :
    PL sz (fun x => a x && b x) encIn encBool := PL.ls₂ HypRecov.IMPL.LS.and ha hb
section Inv
variable {R : Type} {O : FOps R} {Pv : R → Prop} (hc : O.Closed Pv)
include hc
theorem rRound_inv (D B : ℕ) (g : R) (hg : Pv g) (L : List Bool) (s : R × List (List R))
    (h1 : Pv s.1) (h2 : ∀ f ∈ s.2, ∀ e ∈ f, Pv e) (h3 : tot s.2 ≤ B) :
    Pv (L.foldl (rRoundStep O D B g) s).1 ∧ (∀ f ∈ (L.foldl (rRoundStep O D B g) s).2, ∀ e ∈ f, Pv e) ∧
      tot (L.foldl (rRoundStep O D B g) s).2 ≤ B := by
  refine foldl_inv (fun s : R × List (List R) => Pv s.1 ∧ (∀ f ∈ s.2, ∀ e ∈ f, Pv e) ∧ tot s.2 ≤ B)
    (rRoundStep O D B g) L s ⟨h1, h2, h3⟩ (fun s a _ hs => ⟨hc.mul _ _ hs.1 hg, ?_, tot_rCap_le _ _⟩)
  intro f hf e he
  have hf' := (rCap_sublist B _).subset hf
  rw [rFlatSplit_eq, List.mem_flatMap] at hf'
  obtain ⟨a, -, ha⟩ := hf'
  exact rSplitOne_valid hc D s.1 a f ha e he
theorem getD_valid' (l : List R) (hl : ∀ e ∈ l, Pv e) (i : ℕ) (d : R) (hd : Pv d) :
    Pv (l.getD i d) := by
  rw [List.getD_eq_getElem?_getD]
  cases h : l[i]? with
  | none => exact hd
  | some a => exact hl a (List.mem_of_getElem? h)
end Inv
theorem rInitF_inv {R : Type} {O : FOps R} {Pv : R → Prop} (hc : O.Closed Pv) (P : List R) :
    (∀ f ∈ rInitF O P, ∀ e ∈ f, Pv e) ∧ tot (rInitF O P) ≤ P.length + 1 := by
  refine ⟨fun f hf e he => ?_, ?_⟩
  · unfold rInitF rKeep at hf
    split_ifs at hf
    · simp at hf
    · rw [List.mem_singleton] at hf; subst hf; exact rTrim_valid hc _ e he
  · have := tot_rKeep_le O (rTrim O P)
    have := length_rTrim_le O P
    unfold rInitF; omega
theorem rSplitAllG_state_inv {R : Type} {O : FOps R} {Pv : R → Prop} (hc : O.Closed Pv)
    (D nb : ℕ) (g : R) (P : List R) (i : ℕ) :
    Pv (((List.replicate nb true).take i).foldl (rRoundStep O D (3 * P.length + 3) (O.norm g))
        (O.one, rInitF O P)).1 ∧
    (∀ f ∈ (((List.replicate nb true).take i).foldl (rRoundStep O D (3 * P.length + 3) (O.norm g))
        (O.one, rInitF O P)).2, ∀ e ∈ f, Pv e) ∧
    tot (((List.replicate nb true).take i).foldl (rRoundStep O D (3 * P.length + 3) (O.norm g))
        (O.one, rInitF O P)).2 ≤ 3 * P.length + 3 := by
  obtain ⟨i1, i2⟩ := rInitF_inv hc P
  exact rRound_inv hc D _ (O.norm g) (hc.norm g) ((List.replicate nb true).take i)
    (O.one, rInitF O P) hc.one i1 (by dsimp only; omega)
theorem rSplitAllG_inv {R : Type} {O : FOps R} {Pv : R → Prop} (hc : O.Closed Pv)
    (D nb : ℕ) (g : R) (P : List R) :
    (∀ f ∈ rSplitAllG O D nb g P, ∀ e ∈ f, Pv e) ∧ tot (rSplitAllG O D nb g P) ≤ 3 * P.length + 3 := by
  have := rSplitAllG_state_inv hc D nb g P nb
  rw [List.take_of_length_le (by simp)] at this
  exact ⟨this.2.1, this.2.2⟩
abbrev eRd (U : UFam) :=
  encPair (encPair (encPair U.encPar (encPair Turing.MultiTapeTM.encNat (encPair Turing.MultiTapeTM.encNat U.encR)))
    (encPair U.encR (encList U.eL))) encBool
theorem rRoundStep_eq {R : Type} (O : FOps R) (D B : ℕ) (g : R) (s : R × List (List R)) (bit : Bool) :
    rRoundStep O D B g s bit = (O.mul s.1 g, rCap B (rFlatSplit O D s.1 s.2)) := rfl
theorem rRoundStep_pl : PL (fun y : ((U.Par × (ℕ × (ℕ × U.R))) × (U.R × List (List U.R))) × Bool =>
      U.w y.1.1.1 * (tot y.1.2.2 + 1) + y.1.1.2.1)
    (fun y => rRoundStep (U.ops y.1.1.1) y.1.1.2.1 y.1.1.2.2.1 y.1.1.2.2.2 y.1.2 y.2) (eRd U)
    (encPair U.encR (encList U.eL)) := by
  let S := fun y : ((U.Par × (ℕ × (ℕ × U.R))) × (U.R × List (List U.R))) × Bool =>
      U.w y.1.1.1 * (tot y.1.2.2 + 1) + y.1.1.2.1
  have hp : PL S (fun y => y.1.1.1) (eRd U) U.encPar := PL.fst' (PL.fst' pl_fst)
  have hD : PL S (fun y => y.1.1.2.1) (eRd U) Turing.MultiTapeTM.encNat := PL.fst' (PL.snd' (PL.fst' pl_fst))
  have hB : PL S (fun y => y.1.1.2.2.1) (eRd U) Turing.MultiTapeTM.encNat :=
    PL.fst' (PL.snd' (PL.snd' (PL.fst' pl_fst)))
  have hg : PL S (fun y => y.1.1.2.2.2) (eRd U) U.encR :=
    PL.snd' (PL.snd' (PL.snd' (PL.fst' pl_fst)))
  have hb : PL S (fun y => y.1.2.1) (eRd U) U.encR := PL.fst' (PL.snd' pl_fst)
  have hfs : PL S (fun y => y.1.2.2) (eRd U) (encList U.eL) := PL.snd' (PL.snd' pl_fst)
  have hw0 : ∀ y, U.w y.1.1.1 ≤ S y := fun y => by
    have := Nat.le_mul_of_pos_right (U.w y.1.1.1) (show 0 < tot y.1.2.2 + 1 by omega)
    simp only [S]; omega
  have hm : PL S (fun y => (U.ops y.1.1.1).mul y.1.2.1 y.1.1.2.2.2) (eRd U) U.encR :=
    mulC hp hb hg hw0
  have hF : PL S (fun y => rFlatSplit (U.ops y.1.1.1) y.1.1.2.1 y.1.2.1 y.1.2.2) (eRd U)
      (encList U.eL) := rFlatSplit_pl hp hD hb hfs fun y => le_refl _
  have hC : PL S (fun y => rCap y.1.1.2.2.1 (rFlatSplit (U.ops y.1.1.1) y.1.1.2.1 y.1.2.1 y.1.2.2))
      (eRd U) (encList U.eL) := rCap_pl hB hF
  exact (hm.prod hC).congr fun y =>
    (rRoundStep_eq (U.ops y.1.1.1) y.1.1.2.1 y.1.1.2.2.1 y.1.1.2.2.2 y.1.2 y.2).symm
theorem rRootsTrG_length {R : Type} (O : FOps R) (D nb : ℕ) (g : R) (P l : List R)
    (hl : rRootsTrG O D nb g P = some l) : l.length ≤ P.length := by
  unfold rRootsTrG at hl
  split_ifs at hl with h
  rw [Option.some.injEq] at hl
  rw [← hl, List.length_map]
  rw [Bool.and_eq_true, decide_eq_true_iff] at h
  exact h.2
theorem rSplitAllG_eq {R : Type} (O : FOps R) (D nb : ℕ) (g : R) (P : List R) :
    rSplitAllG O D nb g P = ((List.replicate nb true).foldl (rRoundStep O D (3 * P.length + 3) (O.norm g))
      (O.one, rInitF O P)).2 := rfl
theorem rSplitAllG_pl {D nb : γ → ℕ} {g : γ → U.R} {P : γ → List U.R}
    (hpar : PL sz par encIn U.encPar) (hD : PL sz D encIn Turing.MultiTapeTM.encNat) (hnb : PL sz nb encIn Turing.MultiTapeTM.encNat)
    (hg : PL sz g encIn U.encR) (hP : PL sz P encIn U.eL)
    (hw : ∀ x, U.w (par x) * ((P x).length + 1) + D x + nb x ≤ sz x) :
    PL sz (fun x => rSplitAllG (U.ops (par x)) (D x) (nb x) (g x) (P x)) encIn (encList U.eL) := by
  have hwP : ∀ x, U.w (par x) * ((P x).length + 1) ≤ sz x := fun x => by have := hw x; omega
  have hw0 : ∀ x, U.w (par x) ≤ sz x := fun x => by
    have := Nat.le_mul_of_pos_right (U.w (par x)) (show 0 < (P x).length + 1 by omega); have := hwP x; omega
  have hB : PL sz (fun x => 3 * (P x).length + 3) encIn Turing.MultiTapeTM.encNat :=
    PL.add'' (PL.mul'' (PL.const 3) (PL.ls HypRecov.IMPL.LS.lenN hP)) (PL.const 3)
  have hgn : PL sz (fun x => (U.ops (par x)).norm (g x)) encIn U.encR := normC hpar hg hw0
  have hparam : PL sz (fun x => (par x, (D x, (3 * (P x).length + 3, (U.ops (par x)).norm (g x)))))
      encIn (encPair U.encPar (encPair Turing.MultiTapeTM.encNat (encPair Turing.MultiTapeTM.encNat U.encR))) :=
    hpar.prod (hD.prod (hB.prod hgn))
  have hlist : PL sz (fun x => List.replicate (nb x) true) encIn Turing.MultiTapeTM.encBits :=
    PL.ls LS.unaryBits (PL.natToUnary.comp_le hnb fun x => by have := hw x; omega)
  have hT : PL sz (fun x => rTrim (U.ops (par x)) (P x)) encIn U.eL := rTrim_pl hpar hP hwP
  have hinit : PL sz (fun x => ((U.ops (par x)).one, rInitF (U.ops (par x)) (P x))) encIn
      (encPair U.encR (encList U.eL)) :=
    (oneC hpar hw0).prod (rKeep_pl hpar hT fun x =>
      (Nat.mul_le_mul_left _ (by have := length_rTrim_le (U.ops (par x)) (P x); omega)).trans (hwP x))
  have hfold := PL.foldlWith (encA := encBool) (encL := Turing.MultiTapeTM.encBits)
    (encB := encPair U.encR (encList U.eL))
    (par := fun x : γ => (par x, (D x, (3 * (P x).length + 3, (U.ops (par x)).norm (g x)))))
    (list := fun x : γ => List.replicate (nb x) true)
    (init := fun x : γ => ((U.ops (par x)).one, rInitF (U.ops (par x)) (P x)))
    (step := fun (q : U.Par × (ℕ × (ℕ × U.R))) => rRoundStep (U.ops q.1) q.2.1 q.2.2.1 q.2.2.2)
    hparam hlist hinit rRoundStep_pl
    ⟨25, fun x i _ => by
      obtain ⟨i1, i2, i3⟩ := rSplitAllG_state_inv (U.closed (par x)) (D x) (nb x) (g x) (P x) i
      have e1 := U.len_valid _ _ i1
      have e2 := encLL_le i2
      have := hwP x
      have := Nat.le_mul_of_pos_right (U.w (par x)) (show 0 < (P x).length + 1 by omega)
      have := U.w_pos (par x)
      have h4 : 2 * (2 * U.w (par x) + 1) * tot (((List.replicate (nb x) true).take i).foldl
          (rRoundStep (U.ops (par x)) (D x) (3 * (P x).length + 3) ((U.ops (par x)).norm (g x)))
          ((U.ops (par x)).one, rInitF (U.ops (par x)) (P x))).2 ≤
          18 * (U.w (par x) * ((P x).length + 1)) := by
        have := Nat.mul_le_mul_left (2 * (2 * U.w (par x) + 1)) i3
        nlinarith
      dsimp only
      rw [length_encPair]
      omega⟩
    ⟨4, fun x i _ => by
      obtain ⟨-, -, i3⟩ := rSplitAllG_state_inv (U.closed (par x)) (D x) (nb x) (g x) (P x) i
      have := Nat.mul_le_mul_left (U.w (par x)) (show tot (((List.replicate (nb x) true).take i).foldl
          (rRoundStep (U.ops (par x)) (D x) (3 * (P x).length + 3) ((U.ops (par x)).norm (g x)))
          ((U.ops (par x)).one, rInitF (U.ops (par x)) (P x))).2 + 1 ≤ 4 * ((P x).length + 1) by omega)
      rw [Nat.mul_left_comm] at this
      have := hw x
      dsimp only
      omega⟩
  exact (PL.snd' hfold).congr fun x => (rSplitAllG_eq _ _ _ _ _).symm
theorem rAllDeg1_pl {fs : γ → List (List U.R)} (hpar : PL sz par encIn U.encPar)
    (hfs : PL sz fs encIn (encList U.eL)) (hw : ∀ x, U.w (par x) * (tot (fs x) + 1) ≤ sz x) :
    PL sz (fun x => rAllDeg1 (U.ops (par x)) (fs x)) encIn encBool := by
  have hstep : PL (fun y : (U.Par × Bool) × List U.R => U.w y.1.1 * (y.2.length + 1))
      (fun y => y.1.2 && decide (rDeg (U.ops y.1.1) y.2 = 1)) (encPair (encPair U.encPar encBool) U.eL)
      encBool := by
    have hp : PL (fun y : (U.Par × Bool) × List U.R => U.w y.1.1 * (y.2.length + 1)) (fun y => y.1.1)
        (encPair (encPair U.encPar encBool) U.eL) U.encPar := PL.fst' pl_fst
    have ha : PL (fun y : (U.Par × Bool) × List U.R => U.w y.1.1 * (y.2.length + 1)) (fun y => y.1.2)
        (encPair (encPair U.encPar encBool) U.eL) encBool := PL.snd' pl_fst
    have hd : PL (fun y : (U.Par × Bool) × List U.R => U.w y.1.1 * (y.2.length + 1))
        (fun y => rDeg (U.ops y.1.1) y.2) (encPair (encPair U.encPar encBool) U.eL) Turing.MultiTapeTM.encNat :=
      rDeg_pl hp pl_snd fun _ => le_refl _
    exact PL.and'' ha (PL.natEq'' hd (PL.const 1))
  have hfold := PL.foldlWith (encA := U.eL) (encL := encList U.eL) (encB := encBool)
    (par := par) (list := fs) (init := fun _ => true)
    (step := fun (p : U.Par) (a : Bool) (h : List U.R) => a && decide (rDeg (U.ops p) h = 1))
    hpar hfs (PL.const true) hstep
    ⟨1, fun x i _ => by
      have : ∀ c : Bool, (encBool c).length = 1 := by intro c; cases c <;> rfl
      rw [this]; omega⟩
    ⟨1, fun x i hi => by
      have := le_tot_of_mem (List.getElem_mem hi)
      have := Nat.mul_le_mul_left (U.w (par x)) (show (fs x)[i].length + 1 ≤ tot (fs x) + 1 by omega)
      have := hw x
      dsimp only
      omega⟩
  exact hfold.congr fun x => rfl
theorem rLinRoot_pl : PL (fun q : U.Par × List U.R => U.w q.1) (fun q => rLinRoot (U.ops q.1) q.2)
    (encPair U.encPar U.eL) U.encR := by
  have hp : PL (fun q : U.Par × List U.R => U.w q.1) (fun q => q.1) (encPair U.encPar U.eL)
    U.encPar := pl_fst
  have hl : PL (fun q : U.Par × List U.R => U.w q.1) (fun q => q.2) (encPair U.encPar U.eL)
    U.eL := pl_snd
  have hz : PL (fun q : U.Par × List U.R => U.w q.1) (fun q => (U.ops q.1).zero)
      (encPair U.encPar U.eL) U.encR := zeroC hp fun _ => le_refl _
  have h0 : PL (fun q : U.Par × List U.R => U.w q.1) (fun q => q.2.getD 0 (U.ops q.1).zero)
      (encPair U.encPar U.eL) U.encR := getDzC hl (PL.const 0) hz
  have h1 : PL (fun q : U.Par × List U.R => U.w q.1) (fun q => q.2.getD 1 (U.ops q.1).zero)
      (encPair U.encPar U.eL) U.encR := getDzC hl (PL.const 1) hz
  exact (mulC hp (negC hp h0 fun _ => le_refl _) (invC hp h1 fun _ => le_refl _)
    fun _ => le_refl _).congr fun q => rfl
theorem rRootsTrG_eq {R : Type} (O : FOps R) (D nb : ℕ) (g : R) (P : List R) :
    rRootsTrG O D nb g P =
      if rAllDeg1 O (rSplitAllG O D nb g P) && decide ((rSplitAllG O D nb g P).length ≤ P.length)
      then some ((rSplitAllG O D nb g P).map (rLinRoot O)) else none := rfl
theorem rRootsTrG_pl {D nb : γ → ℕ} {g : γ → U.R} {P : γ → List U.R}
    (hpar : PL sz par encIn U.encPar) (hD : PL sz D encIn Turing.MultiTapeTM.encNat) (hnb : PL sz nb encIn Turing.MultiTapeTM.encNat)
    (hg : PL sz g encIn U.encR) (hP : PL sz P encIn U.eL)
    (hw : ∀ x, U.w (par x) * ((P x).length + 1) + D x + nb x ≤ sz x) :
    PL sz (fun x => rRootsTrG (U.ops (par x)) (D x) (nb x) (g x) (P x)) encIn (encOption U.eL) := by
  refine PL.scaleDown 4 ?_
  have hp : PL (fun x => 4 * sz x) par encIn U.encPar := hpar.scaleUp 4 (by omega)
  have hP4 : PL (fun x => 4 * sz x) P encIn U.eL := hP.scaleUp 4 (by omega)
  have hS : PL (fun x => 4 * sz x) (fun x => rSplitAllG (U.ops (par x)) (D x) (nb x) (g x) (P x))
      encIn (encList U.eL) :=
    rSplitAllG_pl hp (hD.scaleUp 4 (by omega)) (hnb.scaleUp 4 (by omega)) (hg.scaleUp 4 (by omega))
      hP4 fun x => by have := hw x; omega
  have hb4 : ∀ x, U.w (par x) * (tot (rSplitAllG (U.ops (par x)) (D x) (nb x) (g x) (P x)) + 1) ≤
      4 * sz x := fun x => by
    have := (rSplitAllG_inv (U.closed (par x)) (D x) (nb x) (g x) (P x)).2
    have := Nat.mul_le_mul_left (U.w (par x))
      (show tot (rSplitAllG (U.ops (par x)) (D x) (nb x) (g x) (P x)) + 1 ≤ 4 * ((P x).length + 1) by
        omega)
    rw [Nat.mul_left_comm] at this
    have := hw x
    omega
  have hA : PL (fun x => 4 * sz x)
      (fun x => rAllDeg1 (U.ops (par x)) (rSplitAllG (U.ops (par x)) (D x) (nb x) (g x) (P x)))
      encIn encBool := rAllDeg1_pl hp hS hb4
  have hc := PL.and'' hA (PL.natLe'' (PL.ls HypRecov.IMPL.LS.lenN hS) (PL.ls HypRecov.IMPL.LS.lenN hP4))
  have hmap : PL (fun x => 4 * sz x)
      (fun x => (rSplitAllG (U.ops (par x)) (D x) (nb x) (g x) (P x)).map
        fun a => rLinRoot (U.ops (par x, a).1) (par x, a).2) encIn (encList U.encR) :=
    PL.mapWith (f := fun q : U.Par × List U.R => rLinRoot (U.ops q.1) q.2) rLinRoot_pl hp hS
      ⟨1, fun x a _ => by
        have := Nat.le_mul_of_pos_right (U.w (par x))
          (show 0 < tot (rSplitAllG (U.ops (par x)) (D x) (nb x) (g x) (P x)) + 1 by omega)
        have := hb4 x
        dsimp only; omega⟩
      ⟨9, fun x => by
        obtain ⟨v1, v2⟩ := rSplitAllG_inv (U.closed (par x)) (D x) (nb x) (g x) (P x)
        have e := length_encList_le U.encR
          ((rSplitAllG (U.ops (par x)) (D x) (nb x) (g x) (P x)).map
            fun a => rLinRoot (U.ops (par x, a).1) (par x, a).2) (b := U.w (par x)) (fun a ha => by
            obtain ⟨l, hlm, rfl⟩ := List.mem_map.1 ha
            exact U.len_valid _ _ ((U.closed _).mul _ _ ((U.closed _).neg _
              (getD_valid' (U.closed _) l (v1 l hlm) _ _ (U.closed _).zero))
              ((U.closed _).inv _ (getD_valid' (U.closed _) l (v1 l hlm) _ _ (U.closed _).zero))))
        rw [List.length_map] at e
        have hl := length_le_tot (rSplitAllG (U.ops (par x)) (D x) (nb x) (g x) (P x))
        have := hb4 x
        have := U.w_pos (par x)
        have := Nat.mul_le_mul_right (2 * U.w (par x) + 1) hl
        have : (2 * U.w (par x) + 1) * (tot (rSplitAllG (U.ops (par x)) (D x) (nb x) (g x) (P x))) ≤
            3 * (U.w (par x) * (tot (rSplitAllG (U.ops (par x)) (D x) (nb x) (g x) (P x)) + 1)) := by
          nlinarith
        dsimp only
        nlinarith⟩
  have hfin := PL.ite hc (PL.ls HypRecov.IMPL.FLOW.LS.someP hmap) (PL.const none)
  exact hfin.congr fun x => (rRootsTrG_eq _ _ _ _ _).symm
def ΦTr (U : UFam) (q : U.Par × ℕ × ℕ × U.R × List U.R) : ℕ :=
  U.w q.1 * (q.2.2.2.2.length + 1) + q.2.1 + q.2.2.1
abbrev eTrIn (U : UFam) : U.Par × ℕ × ℕ × U.R × List U.R ↪ List Bool :=
  encPair U.encPar (encPair Turing.MultiTapeTM.encNat (encPair Turing.MultiTapeTM.encNat (encPair U.encR U.eL)))
theorem rootsTrG_inO :
    PL (ΦTr U) (fun q => rRootsTrG (U.ops q.1) q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2) (eTrIn U)
      (encOption U.eL) :=
  rRootsTrG_pl (PL.fst' PL.id) (PL.fst' (PL.snd' PL.id)) (PL.fst' (PL.snd' (PL.snd' PL.id)))
    (PL.fst' (PL.snd' (PL.snd' (PL.snd' PL.id)))) (PL.snd' (PL.snd' (PL.snd' (PL.snd' PL.id))))
    fun _ => le_refl _
theorem gf_rootsTr (l D nb : ℕ) (g : GFB l) (P : List (GFB l)) :
    (SYN.rootsTr D ((List.range nb).map (g ^ ·)) P).map (List.map Subtype.val) =
      rRootsTrG (gfOps l) D nb g.1 (P.map Subtype.val) := by
  have h := rRootsTrG_map (gfHom l) D nb g P
  rw [rRootsTrG_field] at h
  exact h.symm
end HypRecov.IMPL.SYN

end



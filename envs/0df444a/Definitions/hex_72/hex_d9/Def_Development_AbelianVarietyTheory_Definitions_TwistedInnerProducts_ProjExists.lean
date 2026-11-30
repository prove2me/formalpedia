-- Prove2me | Definitions.hex_72.hex_d9.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_ProjExists
-- name    : Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_ProjExists
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-28T03:48:26.347965+00:00
-- url     : https://prove2.me/theorems/72d9a061-63b9-4089-b3b1-88a8836d13ca
-- title:
--   Proj Exists
-- statement:
--   Definitions and structural lemmas for Proj Exists, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/TwistedInnerProducts/ProjExists.lean

import Mathlib
import Definitions.hex_cb.hex_7f.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RelevantZeroGramTerms
import Definitions.hex_f6.hex_a1.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_LinMulti
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BdR.map_refl
attribute [local simp] Reformulated.AutPerF.BdRPlus.mapEquiv_apply
attribute [local simp] Reformulated.AutPerF.BdRPlus.thetaC_wittSection
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.frob_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.map_id
attribute [local simp] Reformulated.AutPerF.Bst.map_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus


set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Finset Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants GlobalTheory.Ell
open scoped InnerProductSpace
namespace GlobalTheory.SepReal
variable {n : ℕ}
abbrev Mat (n : ℕ) : Type := Matrix (Fin n) (Fin n) ℂ
def embH (e : Option (Fin n) ≃ Fin (n + 1)) (h : Mat n) : Mat (n + 1) :=
  fun a b => match e.symm a, e.symm b with
    | some i, some j => h i j
    | none, none => 1
    | _, _ => 0
def embL (e : Option (Fin n) ≃ Fin (n + 1)) (X : Mat n) : Mat (n + 1) :=
  fun a b => match e.symm a, e.symm b with
    | some i, some j => X i j
    | _, _ => 0
def Signs (e : Option (Fin n) ≃ Fin (n + 1)) (ε : Fin (n + 1) → Bool) (ε' : Fin n → Bool) : Prop :=
  ε (e none) = true ∧ ∀ i, ε (e (some i)) = ε' i
def hsn {m : ℕ} (g : Mat m) : ℝ := Real.sqrt (∑ a, ∑ b, ‖g a b‖ ^ 2)
def colLen (e : Option (Fin n) ≃ Fin (n + 1)) (g : Mat (n + 1)) : ℝ := Real.sqrt (∑ a, ‖g a (e none)‖ ^ 2)
def Interlaced (ε : Fin (n + 1) → Bool) (lam : Fin (n + 1) → ℝ) (ε' : Fin n → Bool) (mu : Fin n → ℝ) : Prop :=
  ∀ x y : Fin (n + 1) ⊕ Fin n, Sum.elim lam mu y < Sum.elim lam mu x →
    (∀ z, ¬ (Sum.elim lam mu y < Sum.elim lam mu z ∧ Sum.elim lam mu z < Sum.elim lam mu x)) →
      (Sum.elim ε ε' x = Sum.elim ε ε' y ↔ x.isLeft ≠ y.isLeft)
section Reps
variable {H H' : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [NormedAddCommGroup H'] [InnerProductSpace ℂ H']
def IsHMap (e : Option (Fin n) ≃ Fin (n + 1)) (ε' : Fin n → Bool) (π : Mat (n + 1) → (H →L[ℂ] H)) (σ : Mat n → (H' →L[ℂ] H'))
    (j : H' →L[ℂ] H) : Prop := ∀ h ∈ UJset ε', ∀ w, j (σ h w) = π (embH e h) (j w)
def IsProj (e : Option (Fin n) ≃ Fin (n + 1)) (ε' : Fin n → Bool) (π : Mat (n + 1) → (H →L[ℂ] H)) (σ : Mat n → (H' →L[ℂ] H'))
    (j : H' →L[ℂ] H) (P : H →L[ℂ] H') : Prop :=
  IsHMap e ε' π σ j ∧ (∀ w, ‖j w‖ = ‖w‖) ∧ (∀ v w, ⟪j w, v⟫_ℂ = ⟪w, P v⟫_ℂ) ∧ ∀ j', IsHMap e ε' π σ j' → ∃ c : ℂ, j' = c • j
end Reps
structure Par (e : Option (Fin n) ≃ Fin (n + 1)) (ε : Fin (n + 1) → Bool) (lam : Fin (n + 1) → ℝ) (ε' : Fin n → Bool) (mu : Fin n → ℝ)
    (B : ℝ) : Prop where

  signs : Signs e ε ε'

  three_le : 3 ≤ n

  hlam : IsHCParam lam

  hmu : IsHCParam mu

  word : Interlaced ε lam ε' mu

  word' : ∀ s, Interlaced ε (lam - Pi.single s 1) ε' mu

  wide : ∀ a c, a < c → 2 ≤ lam a - lam c

  wide' : ∀ a c, a < c → 2 ≤ mu a - mu c

  gap : GapAtLeast ε lam (1000 * ((n : ℝ) + 1) ^ 3)

  gap' : GapAtLeast ε' mu (1000 * ((n : ℝ) + 1) ^ 3)

  neg : ∃ i, ε' i = false

  pos : (univ.filter fun i => ε' i = false).card ≤ (univ.filter fun i => ε' i = true).card

  bound : (∀ a, |lam a| ≤ B) ∧ ∀ i, |mu i| ≤ B
def ForPair (Q : ∀ (n : ℕ) (_ : Option (Fin n) ≃ Fin (n + 1)) (_ : Fin (n + 1) → Bool) (_ : Fin (n + 1) → ℝ) (_ : Fin n → Bool)
    (_ : Fin n → ℝ) (_ : ℝ) (H H' : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [NormedAddCommGroup H'] [InnerProductSpace ℂ H'],
    (Mat (n + 1) → (H →L[ℂ] H)) → (Mat n → (H' →L[ℂ] H')) → Prop) : Prop :=
  ∀ (n : ℕ) (e : Option (Fin n) ≃ Fin (n + 1)) (ε : Fin (n + 1) → Bool) (lam : Fin (n + 1) → ℝ) (ε' : Fin n → Bool) (mu : Fin n → ℝ)
    (B : ℝ), Par e ε lam ε' mu B → ∀ (H H' : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [NormedAddCommGroup H']
      [InnerProductSpace ℂ H'] (π : Mat (n + 1) → (H →L[ℂ] H)) (σ : Mat n → (H' →L[ℂ] H')), IsDS ε lam π → IsDS ε' mu σ →
      Q n e ε lam ε' mu B H H' π σ
def big (C : ℝ) (n : ℕ) (B : ℝ) : ℝ := Real.exp (C * ((n : ℝ) + 1) ^ 4 * Real.log (8 * ((n : ℝ) + 1) * B))
def nbh {m : ℕ} (ε : Fin m → Bool) (δ : ℝ) : Set (UJ ε) := {g | hsn (umat g - 1) ≤ δ}
def Moment : Prop := ∃ C : ℝ, 0 < C ∧ ForPair fun n e ε lam ε' mu B _ _ _ _ _ _ π σ => ∀ j P, IsProj e ε' π σ j P →
  ∀ v₀ w₀, IsLowUnit ε lam π v₀ → IsLowUnit ε' mu σ w₀ →
    ∫⁻ g, ENNReal.ofReal (colLen e (umat g⁻¹) ^ 2 * ‖⟪j w₀, π (umat g) v₀⟫_ℂ‖ ^ 2) ∂muG ε ≤
      ENNReal.ofReal ((8 * ((n : ℝ) + 1) * B) ^ (C * ((n : ℝ) + 1))) * ∫⁻ g, ENNReal.ofReal (‖⟪j w₀, π (umat g) v₀⟫_ℂ‖ ^ 2) ∂muG ε
def LargeProj : Prop := ∃ C : ℝ, 0 < C ∧ ForPair fun n e ε lam ε' _ B _ _ _ _ _ _ π σ => ∀ j P, IsProj e ε' π σ j P →
  ∀ v₀, IsLowUnit ε lam π v₀ → ∀ d, IsFdeg (muG ε') σ d → ∃ g₀ ∈ UJset ε, hsn g₀ ≤ (8 * ((n : ℝ) + 1) * B) ^ (C * ((n : ℝ) + 1)) ∧
    ((muG ε') (nbh ε' (1 / 4))).toReal ≤ big C n B * (‖P (π g₀ v₀)‖ ^ 2 / d)
def RealInput : Prop := ∃ C : ℝ, 0 < C ∧ ForPair fun n e ε lam ε' _ B H H' _ _ _ _ π σ =>
  ∃ (v₀ v : H) (g₀ : Mat (n + 1)) (w' : H') (c : ℝ), IsLowUnit ε lam π v₀ ∧ g₀ ∈ UJset ε ∧ v = π g₀ v₀ ∧
    SmV (lieOf (Jm ε)) π v ∧ SmV (lieOf (Jm ε')) σ w' ∧ ‖w'‖ = 1 ∧ 0 < c ∧
    (∀ a b : H', ∫ h, star ⟪v, π (embH e (umat h)) v⟫_ℂ * ⟪b, σ (umat h) a⟫_ℂ ∂muG ε' = (c : ℂ) * (⟪w', a⟫_ℂ * ⟪b, w'⟫_ℂ)) ∧
    (∀ g ∈ UJset ε, Integrable (fun h => ⟪v, π (g * embH e (umat h)) v⟫_ℂ) (muG ε') ∧
      ∫ h, ‖⟪v, π (g * embH e (umat h)) v⟫_ℂ‖ ∂muG ε' ≤ c * big C n B * colLen e g ^ (-(2 * (n : ℝ) + 7))) ∧
    (∀ X ∈ lieOf (Jm ε'), hsn X ≤ 1 → Integrable (fun h => ⟪dR π (embL e X) v, π (embH e (umat h)) v⟫_ℂ) (muG ε') ∧
      ∫ h, ‖⟪dR π (embL e X) v, π (embH e (umat h)) v⟫_ℂ‖ ∂muG ε' ≤ c * big C n B) ∧
    ∃ A : ℝ, ∀ g ∈ UJset ε, ‖⟪v, π g v⟫_ℂ‖ ≤ A * hsn g ^ (-(20 * ((n : ℝ) + 1) ^ 2))
example : Interlaced (n := 1) ![true, false] ![5 / 2, 1 / 2] ![false] ![0] := by
  intro x y h h'
  rcases x with x | x <;> rcases y with y | y <;> fin_cases x <;> fin_cases y <;> simp at h ⊢ <;> try linarith
  have := h' (Sum.inl 1)
  norm_num at this
def ProjExists : Prop := ForPair fun _ e _ _ ε' _ _ _ _ _ _ _ _ π σ => ∃ j P, IsProj e ε' π σ j P
def eEx : Option (Fin 3) ≃ Fin 4 where
  toFun := fun o => match o with | none => 0 | some i => ![2, 3, 1] i
  invFun := ![none, some 2, some 0, some 1]
  left_inv := by decide
  right_inv := by decide
end GlobalTheory.SepReal
end



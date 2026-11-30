-- Prove2me | Definitions.hex_ee.hex_26.Def_Formalism_SharpRestriction_GrowthBounds_WittFrameLocaliserOrders
-- name    : Formalism_SharpRestriction_GrowthBounds_WittFrameLocaliserOrders
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-28T07:03:25.577113+00:00
-- url     : https://prove2.me/theorems/ee26be86-1adc-4429-8288-425ff4266964
-- title:
--   Witt Frame Localiser Orders
-- statement:
--   Definitions and structural lemmas for Witt Frame Localiser Orders, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/WittFrameLocaliserOrders.lean

import Definitions.hex_a4.hex_dc.Def_Formalism_SharpRestriction_GrowthBounds_SourceCleaning
import Definitions.hex_c2.hex_39.Def_Formalism_PolynomialDimension_DetMulEqSumAdjugate
import Definitions.hex_d6.hex_41.Def_Formalism_SubspaceCounting_ChoiceOfTopsRefined
import Definitions.hex_14.hex_35.Def_Formalism_GrowthSums_LemmaATwoFactList
import Definitions.hex_05.hex_84.Def_Formalism_PolynomialDimension_FinalNum
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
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
open MvPolynomial Finset Classical
namespace Formalism.MainNotions.G.WittFrameLocaliserOrders
open Formalism.MainNotions.G Formalism.MainNotions.SourceCleaning
section InWj
variable {O : Type*} [CommRing O] [IsDomain O] {σ : Type*} {w : O}
end InWj
section Sig
variable {p : ℕ} [Fact p.Prime] {O : Type*} [CommRing O] [IsDomain O]
variable {n' : ℕ} [NeZero n'] [Algebra (WF p n') O] {k : ℕ}
def newVar (w : O) (r : ℕ) (v : TV n' k) : MvPolynomial (TV n' k) (KK O) :=
  if IsNormal r v then C (algebraMap O (KK O) w) * X v else X v
end Sig
end Formalism.MainNotions.G.WittFrameLocaliserOrders
end
noncomputable section
open MvPolynomial Finset Classical
namespace Formalism.MainNotions.G.WittFrameLocaliserOrders
open Formalism.MainNotions.G Formalism.MainNotions.SourceCleaning
def entrywisePowerMinor {R : Type} [CommRing R] {r k : ℕ} (x : Fin r → Fin k → R) (e : Fin r → ℕ) (cols : Fin r → Fin k) : R :=
  (Matrix.of fun l i : Fin r => x l (cols i) ^ e l).det
def columnSetMinor {R : Type} [CommRing R] {r k : ℕ} (x : Fin r → Fin k → R) (e : Fin r → ℕ) (I : Finset (Fin k)) : R :=
  if h : I.card = r then entrywisePowerMinor x e (I.orderEmbOfFin h) else 0
def localiserExpression {R : Type} [CommRing R] {r k : ℕ} (x : ℕ → Fin r → Fin k → R) (e : ℕ → Fin r → ℕ) (Q : ℕ → ℕ)
    (J : ℕ) : R :=
  columnSetMinor (x 0) (e 0) (Ifirst r k) * ∏ I ∈ II r k,
    (∏ j ∈ Finset.range J, columnSetMinor (x j) (e j) (Ifirst r k) ^ (Q j - 1) -
      ∏ j ∈ Finset.range J, columnSetMinor (x j) (e j) I ^ (Q j - 1))
def integralPrimalRow (p n' : ℕ) [Fact p.Prime] [NeZero n'] (O : Type) [CommRing O] [IsDomain O] [Algebra (WF p n') O]
    (w : O) (r : ℕ) {k : ℕ} (h : Matrix (Fin k) (Fin k) (WF p n')) (a : ℤ) (b : Fin k) :
    MvPolynomial (TV n' k) O :=
  ∑ b' : Fin k, (if r ≤ b'.val then C w * X (posOf n' a, b') else X (posOf n' a, b')) *
    C (algebraMap (WF p n') O (sigPow p n' a (h b' b)))
section Entries
variable {p n' : ℕ} [Fact p.Prime] [NeZero n'] {O : Type} [CommRing O] [IsDomain O] [Algebra (WF p n') O] {k : ℕ}
end Entries
section FramesLemmas
variable {n' r : ℕ} [NeZero n'] {Fr : Frames n' r} {L₁ N₁ : ℕ}
end FramesLemmas
def LocaliserNonzeroOffPlane : Prop :=
  ∀ (p n' r k : ℕ) [Fact p.Prime], r ≤ k → ∀ g g' : Matrix (Fin k) (Fin k) (WF p n'), IsGLW g → IsGLW g' →
    ratPlane p n' r g' ≠ ratPlane p n' r g →
    ∃ i c : Fin k, i.val < r ∧ r ≤ c.val ∧ WittVector.constantCoeff ((g'⁻¹ * g) i c) ≠ 0
section Planes
variable {p f r k : ℕ} [Fact p.Prime]
end Planes
end Formalism.MainNotions.G.WittFrameLocaliserOrders
end
noncomputable section
open MvPolynomial Finset Classical Pointwise
namespace Formalism.MainNotions.G.WittFrameLocaliserOrders
open Formalism.MainNotions.G Formalism.MainNotions.SourceCleaning
section Graded
variable {O : Type} [CommRing O] [IsDomain O] {n' r k : ℕ} (w : O) (Fr : Frames n' r)
def uniformiserMonomialTerms (E : ℕ) : Set (MvPolynomial (TV n' k) (KK O)) :=
  {T | ∃ (e : ℕ) (nu : TV n' k →₀ ℕ) (H : MvPolynomial (TV n' k) O), E ≤ e ∧
    (∀ v ∈ nu.support, IsNormal r v ∧ v.1 ∈ Fr.TT) ∧ nu.sum (fun _ m => m) ≤ e ∧ InT r H ∧ OnTops Fr H ∧
    T = C (algebraMap O (KK O) (w ^ e)) * monomial nu 1 * MvPolynomial.map (algebraMap O (KK O)) H}
def uniformiserOrderFiltration (E : ℕ) : AddSubmonoid (MvPolynomial (TV n' k) (KK O)) := AddSubmonoid.closure (uniformiserMonomialTerms w Fr E)
end Graded
section Frames2
variable {n' r : ℕ} [NeZero n'] {Fr : Frames n' r} {L₁ N₁ : ℕ}
end Frames2
section Main
variable {p n' r k : ℕ} [Fact p.Prime] [NeZero n'] {O : Type} [CommRing O] [IsDomain O] [Algebra (WF p n') O]
  (w : O) {Fr : Frames n' r} {L₁ N₁ : ℕ}
def lemmaOneTerms (p : ℕ) (w : O) (Fr : Frames n' r) (Dl : ℕ → MvPolynomial (TV n' k) (KK O)) :
    Set (MvPolynomial (TV n' k) (KK O)) :=
  {T | ∃ (e : ℕ) (ex : ℕ → ℕ) (nu : TV n' k →₀ ℕ) (H : MvPolynomial (TV n' k) O),
    (1 ≤ e ∧ (∀ v ∈ nu.support, IsNormal r v ∧ v.1 ∈ Fr.TT) ∧ nu.sum (fun _ m => m) ≤ e ∧
      InT r H ∧ OnTops Fr H ∧ ∀ j < Fr.J, (alpha p Fr k j : ℤ) - e ≤ ex j) ∧
    T = C (algebraMap O (KK O) (w ^ e)) * monomial nu 1 * (∏ j ∈ Finset.range Fr.J, Dl j ^ ex j) *
      MvPolynomial.map (algebraMap O (KK O)) H}
end Main
end Formalism.MainNotions.G.WittFrameLocaliserOrders
end
noncomputable section
open MvPolynomial Finset Classical
namespace Formalism.MainNotions.G.WittFrameLocaliserOrders
open Formalism.MainNotions.G Formalism.MainNotions.SourceCleaning
section MaximumPrincipleVar
variable {O : Type} [CommRing O] [IsDomain O] {σ : Type}
theorem inWPow_zero_zero (w : O) (j : ℕ) : InWj w (0 : MvPolynomial σ (KK O)) j := fun m => ⟨0, by simp⟩
theorem order_mem_add {w : O} {P Q : MvPolynomial σ (KK O)} {j : ℕ} (hP : InWj w P j) (hQ : InWj w Q j) :
    InWj w (P + Q) j := fun m => by
  obtain ⟨a, ha⟩ := hP m
  obtain ⟨b, hb⟩ := hQ m
  exact ⟨a + b, by rw [coeff_add, ha, hb, ← map_add, mul_add]⟩
theorem inWPow_neg {w : O} {P : MvPolynomial σ (KK O)} {j : ℕ} (hP : InWj w P j) : InWj w (-P) j := fun m => by
  obtain ⟨a, ha⟩ := hP m
  exact ⟨-a, by rw [coeff_neg, ha, ← map_neg, mul_neg]⟩
theorem integral_iff_order_zero (w : O) (P : MvPolynomial σ (KK O)) : InA P ↔ InWj w P 0 := by
  unfold InA InWj
  simp
def wPowerSubgroup (w : O) (j : ℕ) : AddSubgroup (MvPolynomial σ (KK O)) where
  carrier := {P | InWj w P j}
  zero_mem' := inWPow_zero_zero w j
  add_mem' := order_mem_add
  neg_mem' := inWPow_neg
end MaximumPrincipleVar
section SumSquaresSecondDerivative
variable (p n' : ℕ) [Fact p.Prime] [NeZero n'] {O : Type} [CommRing O] [IsDomain O] [Algebra (WF p n') O]
def highOrderTopsSubgroup (w : O) {r k : ℕ} (Fr : Frames n' r) (g : Matrix (Fin k) (Fin k) (WF p n')) (j : ℕ) :
    AddSubgroup (MvPolynomial (TV n' k) (KK O)) where
  carrier := {F | InA F ∧ OnTops Fr F ∧ ∀ g' : Matrix (Fin k) (Fin k) (WF p n'), IsGLW g' →
    ratPlane p n' r g' ≠ ratPlane p n' r g → ordGe p n' O w n' r g' F j}
  zero_mem' := by
    refine ⟨(integral_iff_order_zero w _).2 (inWPow_zero_zero w 0), ?_, ?_⟩
    · intro v hv; simp at hv
    · intro g' _ _
      unfold ordGe InWjRg
      rw [map_zero]; exact inWPow_zero_zero w j
  add_mem' := by
    rintro a b ⟨ha1, ha2, ha3⟩ ⟨hb1, hb2, hb3⟩
    refine ⟨(integral_iff_order_zero w _).2 (order_mem_add ((integral_iff_order_zero w _).1 ha1) ((integral_iff_order_zero w _).1 hb1)), ?_, ?_⟩
    · intro v hv
      rcases Finset.mem_union.1 (MvPolynomial.vars_add_subset a b hv) with h | h
      · exact ha2 v h
      · exact hb2 v h
    · intro g' h1 h2
      have := order_mem_add (ha3 g' h1 h2) (hb3 g' h1 h2)
      unfold ordGe InWjRg at *
      rwa [map_add]
  neg_mem' := by
    rintro a ⟨ha1, ha2, ha3⟩
    refine ⟨(integral_iff_order_zero w _).2 (inWPow_neg ((integral_iff_order_zero w _).1 ha1)), ?_, ?_⟩
    · intro v hv
      rw [MvPolynomial.vars_neg] at hv
      exact ha2 v hv
    · intro g' h1 h2
      have := inWPow_neg (ha3 g' h1 h2)
      unfold ordGe InWjRg at *
      rwa [map_neg]
end SumSquaresSecondDerivative
def SymbolOrderGeLevel (_D : Formalism.BasicNotions.D7) : Prop :=
  ∀ (p n' r k : ℕ) [Fact p.Prime] [NeZero n'] (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    [Algebra (WF p n') O] (S : UniformizedDVR p O), OHyp p n' O S → ∀ hH : CommonHypotheses p n' r k,
  ∀ (Fr : Frames n' r) (L₁ N₁ : ℕ), Fr.Valid L₁ N₁ → ∀ Q : ℕ, TwistBound p Fr Q →
  ∀ g : Matrix (Fin k) (Fin k) (WF p n'), IsGLW g →
  ∀ (c' mu la : ℕ) (τ : Term n' k O), τ.Valid p n' S.w n' r Q g → τ.InTops Fr →
    InWj S.w (τ.sym p n' S.w Fr hH.2.2.1 g c' mu la) τ.level
def RawSymbolOrderRemaining (_D : Formalism.BasicNotions.D7) : Prop :=
  ∀ (p n' r k : ℕ) [Fact p.Prime] [NeZero n'] (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    [Algebra (WF p n') O] (S : UniformizedDVR p O), OHyp p n' O S → ∀ hH : CommonHypotheses p n' r k,
  ∀ (Fr : Frames n' r) (L₁ N₁ : ℕ), Fr.Valid L₁ N₁ → ∀ Q : ℕ, TwistBound p Fr Q →
  ∀ g : Matrix (Fin k) (Fin k) (WF p n'), IsGLW g →
  ∀ (c' mu la : ℕ) (τ : Term n' k O), τ.Valid p n' S.w n' r Q g → τ.InTops Fr →
    InA (τ.raw p n' S.w Fr hH.2.2.1 g c' mu la) ∧ OnTops Fr (τ.raw p n' S.w Fr hH.2.2.1 g c' mu la) ∧
    ∀ g' : Matrix (Fin k) (Fin k) (WF p n'), IsGLW g' → ratPlane p n' r g' ≠ ratPlane p n' r g →
      ordGe p n' O S.w n' r g' (τ.raw p n' S.w Fr hH.2.2.1 g c' mu la) (τ.level + c')
def OrderClaimRemaining (_D : Formalism.BasicNotions.D7) : Prop :=
  ∀ (p n' r k : ℕ) [Fact p.Prime] [NeZero n'] (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    [Algebra (WF p n') O] (S : UniformizedDVR p O), OHyp p n' O S → ∀ hH : CommonHypotheses p n' r k,
  ∀ (Fr : Frames n' r) (L₁ N₁ : ℕ), Fr.Valid L₁ N₁ → ∀ Q : ℕ, TwistBound p Fr Q →
  ∀ g : Matrix (Fin k) (Fin k) (WF p n'), IsGLW g →
  ∀ (c' o mu la : ℕ) (τ : Term n' k O), τ.Valid p n' S.w n' r Q g → τ.InTops Fr → τ.level < o + c' →
    (2 * (Q : ℤ) + 1) * ((o : ℤ) + c' - 1 - τ.level) ≤ mu → ((o : ℤ) + c' - 1 - τ.level) ≤ la →
    ∃ (m : ℕ) (τ' : Fin m → Term n' k O) (mu' la' : Fin m → ℕ) (ρ : MvPolynomial (TV n' k) (KK O)),
      InWj S.w ρ (o + c') ∧
      subst p n' O S.w n' r g (τ.raw p n' S.w Fr hH.2.2.1 g c' mu la) - τ.sym p n' S.w Fr hH.2.2.1 g c' mu la =
        ∑ i, (τ' i).sym p n' S.w Fr hH.2.2.1 g c' (mu' i) (la' i) + ρ ∧
      ∀ i, (τ' i).Valid p n' S.w n' r Q g ∧ (τ' i).InTops Fr ∧ τ.level < (τ' i).level ∧ (τ' i).level < o + c' ∧
        (mu' i : ℤ) = (mu : ℤ) - (2 * (Q : ℤ) + 1) * (((τ' i).level : ℤ) - τ.level) ∧
        (la' i : ℤ) = (la : ℤ) - (((τ' i).level : ℤ) - τ.level)
section B4c
variable {n' k : ℕ}
def coordinatePositionWeight (n' k : ℕ) : TV n' k → (Fin n' → ℕ) := fun v => Pi.single v.1 1
variable {O : Type} [CommRing O] [IsDomain O]
variable {p : ℕ} [Fact p.Prime] [NeZero n'] [Algebra (WF p n') O]
end B4c
section B4d
variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [IsDomain O]
variable {n' : ℕ} [NeZero n'] [Algebra (WF p n') O] {k : ℕ}
variable {r : ℕ} (Fr : Frames n' r)
end B4d
def RawTermOnTops (_D : Formalism.BasicNotions.D7) : Prop :=
  ∀ (p n' r k : ℕ) [Fact p.Prime] [NeZero n'] (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    [Algebra (WF p n') O] (S : UniformizedDVR p O), OHyp p n' O S → ∀ hH : CommonHypotheses p n' r k,
  ∀ (Fr : Frames n' r) (L₁ N₁ : ℕ), Fr.Valid L₁ N₁ → ∀ Q : ℕ, TwistBound p Fr Q →
  ∀ g : Matrix (Fin k) (Fin k) (WF p n'), IsGLW g →
  ∀ (c' mu la : ℕ) (τ : Term n' k O), τ.Valid p n' S.w n' r Q g → τ.InTops Fr →
    OnTops Fr (τ.raw p n' S.w Fr hH.2.2.1 g c' mu la)
section B4e
variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [IsDomain O]
variable {n' : ℕ} [NeZero n'] [Algebra (WF p n') O] {k : ℕ}
end B4e
def DifferenceClaimInCoordinates (_D : Formalism.BasicNotions.D7) : Prop :=
  ∀ (p n' r k : ℕ) [Fact p.Prime] [NeZero n'] (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    [Algebra (WF p n') O] (S : UniformizedDVR p O), OHyp p n' O S → ∀ hH : CommonHypotheses p n' r k,
  ∀ (Fr : Frames n' r) (L₁ N₁ : ℕ), Fr.Valid L₁ N₁ → ∀ Q : ℕ, TwistBound p Fr Q →
  ∀ g : Matrix (Fin k) (Fin k) (WF p n'), IsGLW g →
  ∀ (c' o mu la : ℕ) (τ : Term n' k O), τ.Valid p n' S.w n' r Q g → τ.InTops Fr → τ.level < o + c' →
    (2 * (Q : ℤ) + 1) * ((o : ℤ) + c' - 1 - τ.level) ≤ mu → ((o : ℤ) + c' - 1 - τ.level) ≤ la →
    ∃ (m : ℕ) (τ' : Fin m → Term n' k O) (mu' la' : Fin m → ℕ) (ρ : MvPolynomial (TV n' k) (KK O)),
      InWj S.w ρ (o + c') ∧
      C (algebraMap O (KK O) (S.w ^ τ.i)) *
          ((∏ l, subst p n' O S.w n' r g (τ.ka l)) * (subst p n' O S.w n' r g (Rloc p n' O Fr g)) ^ c' -
            (∏ l, τ.ka0 l) * (subst p n' O S.w n' r g (R0 p n' O Fr g)) ^ c') *
          (∏ j ∈ Finset.range Fr.J, (subst p n' O S.w n' r g (Del p n' O Fr g j)) ^ la) *
          subst p n' O S.w n' r g (DtopProd p n' O Fr hH.2.2.1 g mu) * MvPolynomial.map (algebraMap O (KK O)) τ.h =
        ∑ i, (τ' i).sym p n' S.w Fr hH.2.2.1 g c' (mu' i) (la' i) + ρ ∧
      ∀ i, (τ' i).Valid p n' S.w n' r Q g ∧ (τ' i).InTops Fr ∧ τ.level < (τ' i).level ∧ (τ' i).level < o + c' ∧
        (mu' i : ℤ) = (mu : ℤ) - (2 * (Q : ℤ) + 1) * (((τ' i).level : ℤ) - τ.level) ∧
        (la' i : ℤ) = (la : ℤ) - (((τ' i).level : ℤ) - τ.level)
end Formalism.MainNotions.G.WittFrameLocaliserOrders
end
noncomputable section
open MvPolynomial Finset Classical
namespace Formalism.MainNotions.G.WittFrameLocaliserOrders
open Formalism.MainNotions.G Formalism.MainNotions.SourceCleaning
section S1
variable {p n' : ℕ} [Fact p.Prime] [NeZero n'] {O : Type} [CommRing O] [IsDomain O] [Algebra (WF p n') O] {k : ℕ}
variable {r : ℕ} (Fr : Frames n' r)
end S1
end Formalism.MainNotions.G.WittFrameLocaliserOrders
end
noncomputable section
open MvPolynomial Finset Classical
namespace Formalism.MainNotions.G.WittFrameLocaliserOrders
open Formalism.MainNotions.G Formalism.MainNotions.SourceCleaning
def bd_RestCritModW (_D : Formalism.BasicNotions.D7) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] (_S : UniformizedDVR p O)
    (n' r K : ℕ) [NeZero n'] [NeZero r] [NeZero K]
    (Fr : Frames n' r) (j : ℤ) (m : ℤ → ℤ) (th o : ℤ → ℝ),
  (∀ (A : MvPolynomial (ℤ × Fin r) (FF O)) (G : MvPolynomial (ℤ × Fin K) (FF O)) (M : ℤ → ℤ),
    A ∈ supported (FF O) {v : ℤ × Fin r | v.1 ∈ Fr.letters j} →
    G ∈ supported (FF O) {v : ℤ × Fin K | v.1 ∈ Fr.letters j ∧ ¬ Fr.IsW j v.1} →
    (∀ x ∈ Fr.letters j, ¬ Fr.IsW j x →
      (Even x → lam1S LZ {y | y ≤ x} G ≤ ((M x : ℤ) : WithBot ℤ) ∧
          ((M x + m x : ℤ) : WithTop ℤ) ≤ valS LZ {y | y < x} A) ∧
      (¬ Even x → lam1S LZ {y | y < x} G ≤ ((M x : ℤ) : WithBot ℤ) ∧
          ((M x + m x : ℤ) : WithTop ℤ) ≤ valS LZ {y | y ≤ x} A) ∧
      geR (valS LZ {y | y < x} A) (th x)) →
    (∀ mm ∈ (plEmb (FF O) r K A * nmEmb (FF O) r K G).support, ∀ x ∈ Fr.letters j, ¬ Fr.IsW j x →
      (ordDeg mm x : ℝ) ≤ o x) →
    ∃ P ∈ XX' O r K Fr j m th o,
      MvPolynomial.map (IsLocalRing.residue O) P = plEmb (FF O) r K A * nmEmb (FF O) r K G)
def bd_Ce (r : ℕ) (h : ℝ) : ℝ := ((h + 3) / (10 : ℝ) ^ (-((6 * r + 1 : ℕ) : ℤ)) + 6) * (6 * (r : ℝ) + 1) * 2
def bd_RestOrbit (_D : Formalism.BasicNotions.D7) : Prop :=
  ∀ (r : ℕ) (h : ℝ), 2 ≤ r → 0 ≤ h →
  ∀ (n' : ℕ) [NeZero n'] (TT : Finset (Fin n')) (L₁ L₂ : ℕ) (de x : ℝ),
    Even n' → 1 ≤ L₁ → 2 * L₁ ≤ L₂ → 0 < de → de ≤ 1 → 3 ≤ x → L₂ < goodU de →
    3 * goodG' r de h x ≤ n' → IsGoodOrbit n' TT L₂ (r - 1) r de h x →
    let u := goodU de
    let G' := goodG' r de h x
    let N₁ := orbitWindowCount r de h x
    let T := TT.map Fin.valEmbedding
    let ell := (6 * r + 1) * u
    (∃ F : Frames n' r, F.TT = TT ∧ F.Valid L₁ N₁ ∧
      (∀ j : ℤ, ∀ i < r, ∃ s < n' / ell, Formalism.G0.Marked T r u s ∧
        (F.fr j i % (n' : ℤ)).toNat ∈ Formalism.G0.cell r u s (2 * r + 2 + 2 * i)) ∧
      (∀ s < n' / ell, Formalism.G0.Marked T r u s → ∃ j : ℤ, (F.fr j 0 % (n' : ℤ)).toNat ∈ Formalism.G0.cell r u s (2 * r + 2)) ∧
      (∀ j : ℤ, F.fr j (r - 1) - F.fr (j - 1) 0 ≤ G' ∧ (F.letters j).card ≤ N₁) ∧
      (∀ j : ℤ, ∀ x ∈ F.LLset j, (((F.LLset j).filter (· ≤ x)).card ≤ r ∨
          (F.LLset j).card < ((F.LLset j).filter (· ≤ x)).card + r) → F.GapGt L₂ j x) ∧
      (∀ j : ℤ, F.GapGt L₂ j (F.fr j 0)))
def bd_RestFrames (_D : Formalism.BasicNotions.D7) : Prop :=
  ∀ (r : ℕ) (h : ℝ), 2 ≤ r → 0 ≤ h →
  ∀ (n' : ℕ) [NeZero n'] (TT : Finset (Fin n')) (L₁ L₂ : ℕ) (de x : ℝ),
    Even n' → 1 ≤ L₁ → 2 * L₁ ≤ L₂ → 0 < de → de ≤ 1 → 3 ≤ x → L₂ < goodU de →
    3 * goodG' r de h x ≤ n' → IsGoodOrbit n' TT L₂ (r - 1) r de h x →
    let u := goodU de
    let G' := goodG' r de h x
    let T := TT.map Fin.valEmbedding
    let ell := (6 * r + 1) * u
    (∃ F : Frames n' r, F.TT = TT ∧
      1 ≤ F.J ∧
      (∀ j : ℤ, ∀ i, F.fr (j + F.J) i = F.fr j i + n') ∧
      (∀ j : ℤ, ∀ i, i + 1 < r → F.fr j i < F.fr j (i + 1)) ∧
      (∀ j : ℤ, F.fr j (r - 1) < F.fr (j + 1) 0) ∧
      (∀ j : ℤ, ∀ i, i < r → posOf n' (F.fr j i) ∈ F.TT ∧ Even (F.fr j i)) ∧
      (∀ j : ℤ, ∀ i, ∀ x : ℤ, i + 1 < r → F.fr j i < x → x < F.fr j (i + 1) → posOf n' x ∉ F.TT) ∧
      (∀ j : ℤ, r ≤ (F.LLset j).card ∧
        ∀ x ∈ F.LLset j, (((F.LLset j).filter (· ≤ x)).card ≤ r ∨
          (F.LLset j).card < ((F.LLset j).filter (· ≤ x)).card + r) → Even x) ∧
      (∀ j : ℤ, ∀ i < r, ∃ s < n' / ell, Formalism.G0.Marked T r u s ∧
        (F.fr j i % (n' : ℤ)).toNat ∈ Formalism.G0.cell r u s (2 * r + 2 + 2 * i)) ∧
      (∀ s < n' / ell, Formalism.G0.Marked T r u s → ∃ j : ℤ, (F.fr j 0 % (n' : ℤ)).toNat ∈ Formalism.G0.cell r u s (2 * r + 2)) ∧
      (∀ j : ℤ, F.fr j (r - 1) - F.fr (j - 1) 0 < G') ∧
      (∀ j : ℤ, ∀ x ∈ F.LLset j, (((F.LLset j).filter (· ≤ x)).card ≤ r ∨
          (F.LLset j).card < ((F.LLset j).filter (· ≤ x)).card + r) → F.GapGt L₂ j x) ∧
      (∀ j : ℤ, F.GapGt L₂ j (F.fr j 0)))
end Formalism.MainNotions.G.WittFrameLocaliserOrders
end
noncomputable section
open Finset Classical
namespace Formalism.MainNotions.G.WittFrameLocaliserOrders
open Formalism.MainNotions.G Formalism.MainNotions.SourceCleaning
section Tiles
variable {n' : ℕ} [NeZero n'] (TT : Finset (Fin n')) (r u : ℕ)
def bf_MT (b : ℤ) : Prop :=
  ∀ c : ℕ, 1 ≤ c → c ≤ 6 * r + 1 →
    (Odd c → ∀ y : ℤ, b + (c : ℤ) * u - u ≤ y → y < b + (c : ℤ) * u → posOf n' y ∉ TT) ∧
    (Even c → ∃ x : ℤ, (b + (c : ℤ) * u - u ≤ x ∧ x < b + (c : ℤ) * u ∧ posOf n' x ∈ TT ∧ Even x) ∧
      ∀ y : ℤ, b + (c : ℤ) * u - u ≤ y → y < b + (c : ℤ) * u → posOf n' y ∈ TT → y = x)
def bf_tp (b : ℤ) (c : ℕ) : ℤ :=
  if h : ∃ x : ℤ, (b + (c : ℤ) * u - u ≤ x ∧ x < b + (c : ℤ) * u ∧ posOf n' x ∈ TT ∧ Even x) ∧
      ∀ y : ℤ, b + (c : ℤ) * u - u ≤ y → y < b + (c : ℤ) * u → posOf n' y ∈ TT → y = x
  then Classical.choose h else 0
end Tiles
section Fr
variable {n' : ℕ} [NeZero n'] (TT : Finset (Fin n')) (r u : ℕ)
def bf_F (J : ℕ) (B : ℤ → ℤ) : Frames n' r :=
  ⟨TT, J, fun j i => if i < r then bf_tp TT u (B j) (2 * r + 2 + 2 * i) else B j⟩
variable {TT r u} {J : ℕ} {B : ℤ → ℤ} (hr : 2 ≤ r) (hu : 1 ≤ u) (hMT : ∀ j, bf_MT TT r u (B j))
  (hstep : ∀ j, B j + ((6 * r + 1 : ℕ) : ℤ) * u ≤ B (j + 1))
end Fr
section Asm
variable {n' : ℕ} [NeZero n']
def bf_Seq (TT : Finset (Fin n')) (r u M J : ℕ) (B : ℤ → ℤ) (sidx : ℤ → ℕ) : Prop :=
  1 ≤ J ∧ (∀ j, B (j + J) = B j + n') ∧ (∀ j, bf_MT TT r u (B j)) ∧
  (∀ j, B j + ((6 * r + 1 : ℕ) : ℤ) * u ≤ B (j + 1)) ∧
  (∀ j, B (j + 1) - B j < ((M + 2 : ℕ) : ℤ) * (((6 * r + 1 : ℕ) : ℤ) * u)) ∧
  (∀ j, sidx j < n' / ((6 * r + 1) * u) ∧ Formalism.G0.Marked (TT.map Fin.valEmbedding) r u (sidx j) ∧
    ∃ q : ℤ, B j = (n' : ℤ) * q + (sidx j : ℤ) * (((6 * r + 1 : ℕ) : ℤ) * u)) ∧
  (∀ s < n' / ((6 * r + 1) * u), Formalism.G0.Marked (TT.map Fin.valEmbedding) r u s → ∃ j, sidx j = s)
end Asm
section Enum
variable {n' : ℕ} [NeZero n']
end Enum
section Enum2
variable (T : Finset ℕ) (r u t : ℕ)
def bf_MS : Finset ℕ := (range t).filter (Formalism.G0.Marked T r u)
def bf_ms (a : ℕ) : ℕ :=
  if h : a < (bf_MS T r u t).card then (bf_MS T r u t).orderEmbOfFin rfl ⟨a, h⟩ else 0
variable {T r u t}
end Enum2
section Enum3
variable {n' : ℕ} [NeZero n']
end Enum3
end Formalism.MainNotions.G.WittFrameLocaliserOrders
end
noncomputable section
open MvPolynomial Finset Classical
namespace Formalism.MainNotions.G.WittFrameLocaliserOrders
open Formalism.MainNotions.G Formalism.MainNotions.SourceCleaning
section B3gen
end B3gen
section B3pos
variable {n' : ℕ} [NeZero n']
end B3pos
section B3norm
variable {n' k : ℕ}
def normalVariableWeight (n' k r : ℕ) : TV n' k → ℕ := fun v => if IsNormal r v then 1 else 0
end B3norm
section B3main
variable {p n' r k : ℕ} [Fact p.Prime] [NeZero n'] {O : Type} [CommRing O] [IsDomain O] [Algebra (WF p n') O]
def rowPowerExponent (p : ℕ) (Fr : Frames n' r) (s : ℤ) (l : ℕ) : ℕ := p ^ (s - Arow Fr s l).toNat
def RowsEvenTopsBefore (Fr : Frames n' r) (s : ℤ) : Prop :=
  ∀ l < r, Even (Arow Fr s l) ∧ posOf n' (Arow Fr s l) ∈ Fr.TT ∧ Arow Fr s l < s
def firstKeyMinor (p : ℕ) [Fact p.Prime] (O : Type) [CommRing O] [IsDomain O] [Algebra (WF p n') O] (Fr : Frames n' r)
    (hrk : r ≤ k) (g : Matrix (Fin k) (Fin k) (WF p n')) (s : ℤ) (c : Fin k) : MvPolynomial (TV n' k) (KK O) :=
  (Formalism.CountingSumsFrames.borderedMatrix r (fun i => xg p n' O n' g s (Fin.castLE hrk i)) (xg p n' O n' g s c)
    (Matrix.of fun l i : Fin r => xg p n' O n' g (Arow Fr s l.val) (Fin.castLE hrk i) ^ rowPowerExponent p Fr s l.val)
    (fun l => xg p n' O n' g (Arow Fr s l.val) c ^ rowPowerExponent p Fr s l.val)).det
def pairingKey (p : ℕ) [Fact p.Prime] (O : Type) [CommRing O] [IsDomain O] [Algebra (WF p n') O] (Fr : Frames n' r)
    (g : Matrix (Fin k) (Fin k) (WF p n')) (s : ℤ) (l : Fin r) : MvPolynomial (TV n' k) (KK O) :=
  ∑ c : Fin k, xg p n' O n' g (Arow Fr s l.val) c ^ rowPowerExponent p Fr s l.val * yg p n' O n' g s c
def topPairingMatrix (p : ℕ) (O : Type) [CommRing O] (Fr : Frames n' r) (hrk : r ≤ k) (s : ℤ) :
    Matrix (Fin r) (Fin r) (MvPolynomial (TV n' k) O) :=
  Matrix.of fun l i : Fin r => X (posOf n' (Arow Fr s l.val), Fin.castLE hrk i) ^ rowPowerExponent p Fr s l.val
def firstKeyLeading (p : ℕ) (w : O) (Fr : Frames n' r) (hrk : r ≤ k) (s : ℤ) (c : Fin k) :
    MvPolynomial (TV n' k) (KK O) :=
  C (algebraMap O (KK O) w) *
    MvPolynomial.map (algebraMap O (KK O)) ((-1) ^ r * X (posOf n' s, c) * (topPairingMatrix p O Fr hrk s).det)
def pairingKeyLeadingPart (p : ℕ) (w : O) (Fr : Frames n' r) (hrk : r ≤ k) (s : ℤ) (l : Fin r) :
    MvPolynomial (TV n' k) (KK O) :=
  C (algebraMap O (KK O) w) * MvPolynomial.map (algebraMap O (KK O))
    (Matrix.mulVec (topPairingMatrix p O Fr hrk s) (fun a : Fin r => X (posOf n' s, Fin.castLE hrk a)) l)
def twistedRowIntegral (p : ℕ) [Fact p.Prime] (O : Type) [CommRing O] [IsDomain O] [Algebra (WF p n') O]
    (g : Matrix (Fin k) (Fin k) (WF p n')) (a : ℤ) (b : Fin k) : MvPolynomial (TV n' k) O :=
  ∑ c : Fin k, X (posOf n' a, c) * C (algebraMap (WF p n') O (sigPow p n' a (g c b)))
end B3main
section B3keys
variable {p n' r k : ℕ} [Fact p.Prime] [NeZero n'] {O : Type} [CommRing O] [IsDomain O] [Algebra (WF p n') O]
end B3keys
def RowsEvenTopsInWindow : Prop :=
  ∀ (n' r : ℕ) [NeZero n'] (Fr : Frames n' r) (L₁ N₁ : ℕ), Fr.Valid L₁ N₁ → Even n' → 1 ≤ r →
    ∀ s : ℤ, RowsEvenTopsBefore Fr s
def RowsPairOnPlanes : Prop :=
  ∀ (p n' r k : ℕ) [Fact p.Prime] [NeZero n'] (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    [Algebra (WF p n') O] (S : UniformizedDVR p O), OHyp p n' O S → ∀ hH : CommonHypotheses p n' r k,
  ∀ (Fr : Frames n' r) (L₁ N₁ : ℕ), Fr.Valid L₁ N₁ →
  ∀ g g' : Matrix (Fin k) (Fin k) (WF p n'), IsGLW g → IsGLW g' →
  ∀ s ∈ Fr.TT,
    (Even s.val → ∀ c : Fin k, r ≤ c.val → ordGe p n' O S.w n' r g' (firstKeyMinor p O Fr hH.2.2.1 g (s.val : ℤ) c) 1) ∧
    (¬ Even s.val → ∀ l : Fin r, ordGe p n' O S.w n' r g' (pairingKey p O Fr g (s.val : ℤ) l) 1)
section B3modw
variable {p n' r k : ℕ} [Fact p.Prime] [NeZero n'] {O : Type} [CommRing O] [IsDomain O] [Algebra (WF p n') O]
def newVariableIntegral (w : O) (r : ℕ) (v : TV n' k) : MvPolynomial (TV n' k) O := if IsNormal r v then C w * X v else X v
def dualRowIntegral (w : O) (r : ℕ) (g' g : Matrix (Fin k) (Fin k) (WF p n')) (a : ℤ) (b : Fin k) :
    MvPolynomial (TV n' k) O :=
  ∑ b' : Fin k, newVariableIntegral w r (posOf n' a, b') * C (algebraMap (WF p n') O (sigPow p n' a ((g⁻¹ * g') b b')))
end B3modw
def ExplicitMinorsOrderRemaining : Prop :=
  ∀ (p n' r k : ℕ) [Fact p.Prime] [NeZero n'] (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    [Algebra (WF p n') O] (S : UniformizedDVR p O), OHyp p n' O S → ∀ hH : CommonHypotheses p n' r k,
  ∀ (Fr : Frames n' r) (L₁ N₁ : ℕ), Fr.Valid L₁ N₁ →
  ∀ g g' : Matrix (Fin k) (Fin k) (WF p n'), IsGLW g → IsGLW g' →
  ∀ s ∈ Fr.TT, Even s.val → ∀ c : Fin k, r ≤ c.val →
    ordGe p n' O S.w n' r g' (firstKeyMinor p O Fr hH.2.2.1 g (s.val : ℤ) c) 1
end Formalism.MainNotions.G.WittFrameLocaliserOrders
end
noncomputable section
open MvPolynomial Finset Classical
namespace Formalism.MainNotions.G.WittFrameLocaliserOrders
open Formalism.MainNotions.G Formalism.MainNotions.SourceCleaning
section V
variable {p n' : ℕ} [Fact p.Prime] [NeZero n'] {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  [Algebra (WF p n') O] {k r : ℕ}
end V
end Formalism.MainNotions.G.WittFrameLocaliserOrders
end
noncomputable section
open MvPolynomial Finset Classical
namespace Formalism.MainNotions.G.WittFrameLocaliserOrders
open Formalism.MainNotions.G Formalism.MainNotions.SourceCleaning
section C0
variable {O : Type} [CommRing O] [IsDomain O] {n' k : ℕ}
def bx_Gr (w : O) (r : ℕ) (P : MvPolynomial (TV n' k) (KK O)) : Prop :=
  ∀ m, ∃ c : O, P.coeff m = algebraMap O (KK O) (w ^ normDeg r m * c)
variable {w : O} {r : ℕ}
end C0
section lift_substitution_coeff_divisible
variable {p n' : ℕ} [Fact p.Prime] [NeZero n'] {O : Type} [CommRing O] [IsDomain O] [Algebra (WF p n') O] {k : ℕ}
end lift_substitution_coeff_divisible
end Formalism.MainNotions.G.WittFrameLocaliserOrders
end
noncomputable section
open MvPolynomial Finset Classical Pointwise
namespace Formalism.MainNotions.G.WittFrameLocaliserOrders
open Formalism.MainNotions.G Formalism.MainNotions.SourceCleaning
section Generic
variable {P : Type*} [CommRing P] {ι : Type*} [AddCommMonoid ι] {G : ι → ℕ → Set P}
end Generic
section Concrete
variable {p n' r k : ℕ} [Fact p.Prime] [NeZero n'] {O : Type} [CommRing O] [IsDomain O] [Algebra (WF p n') O]
  (w : O) (Fr : Frames n' r) (Q : ℕ) (g : Matrix (Fin k) (Fin k) (WF p n'))
def bc_KP (A0 : MvPolynomial (TV n' k) (KK O)) (s : ℕ) : Prop :=
  ∃ l : List (MvPolynomial (TV n' k) (KK O) × ℕ × MvPolynomial (TV n' k) (KK O)),
    (∀ y ∈ l, IsKey p n' w n' r Q g y.1 y.2.1 y.2.2 ∧ OnTops Fr y.1 ∧ OnTops Fr y.2.2) ∧
    A0 = (l.map fun y => y.2.2).prod ∧ s = (l.map fun y => y.2.1).sum
variable {w Fr Q g}
variable (Fr)
def bc_IT (H : MvPolynomial (TV n' k) (KK O)) : Prop :=
  ∃ h : MvPolynomial (TV n' k) O, InTV r h ∧ OnTops Fr h ∧ H = MvPolynomial.map (algebraMap O (KK O)) h
variable {Fr}
variable (w Fr Q g)
def bc_gen (Dl : ℕ → MvPolynomial (TV n' k) (KK O)) (idx : ℕ × (ℕ → ℕ)) (E : ℕ) :
    Set (MvPolynomial (TV n' k) (KK O)) :=
  {γ | ∃ (x s e : ℕ) (A0 : MvPolynomial (TV n' k) (KK O)) (ν : TV n' k →₀ ℕ) (y : ℕ → ℕ)
      (H : MvPolynomial (TV n' k) (KK O)),
    bc_KP w Fr Q g A0 s ∧ bc_IT Fr H ∧ (∀ v ∈ ν.support, IsNormal r v ∧ v.1 ∈ Fr.TT) ∧
    x + s = idx.1 + e ∧ E ≤ e ∧ ν.sum (fun _ m => m) ≤ x ∧ ν.sum (fun _ m => m) ≤ (2 * Q + 1) * e ∧
    (∀ j < Fr.J, idx.2 j ≤ y j + e) ∧
    γ = C (algebraMap O (KK O) (w ^ x)) * A0 * monomial ν 1 * (∏ j ∈ Finset.range Fr.J, Dl j ^ y j) * H}
end Concrete
section Generic2
variable {P : Type*} [CommRing P] {ι : Type*} [AddCommMonoid ι] {G : ι → ℕ → Set P}
end Generic2
section Absorb
variable {p n' r k : ℕ} [Fact p.Prime] [NeZero n'] {O : Type} [CommRing O] [IsDomain O] [Algebra (WF p n') O]
  (w : O) (Fr : Frames n' r) (Q : ℕ) (g : Matrix (Fin k) (Fin k) (WF p n'))
local notation "PP" => MvPolynomial (TV n' k) (KK O)
def bc_agen (J : ℕ) (_E : ℕ) : Set PP := {z | ∃ A1 H : PP, bc_KP w Fr Q g A1 J ∧ bc_IT Fr H ∧ z = A1 * H}
variable (hrk : r ≤ k) (c' o mu la L : ℕ)
def bc_Phi (X : PP) : Prop :=
  ∃ (l : List (Term n' k O × ℕ × ℕ)) (ρ : PP), InWj w ρ (o + c') ∧
    X = (l.map fun y => y.1.sym p n' w Fr hrk g c' y.2.1 y.2.2).sum + ρ ∧
    ∀ y ∈ l, y.1.Valid p n' w n' r Q g ∧ y.1.InTops Fr ∧ L < y.1.level ∧ y.1.level < o + c' ∧
      (y.2.1 : ℤ) = (mu : ℤ) - (2 * (Q : ℤ) + 1) * ((y.1.level : ℤ) - L) ∧
      (y.2.2 : ℤ) = (la : ℤ) - ((y.1.level : ℤ) - L)
end Absorb
section Absorb2
variable {p n' r k : ℕ} [Fact p.Prime] [NeZero n'] {O : Type} [CommRing O] [IsDomain O] [Algebra (WF p n') O]
  (w : O) (Fr : Frames n' r) (Q : ℕ) (g : Matrix (Fin k) (Fin k) (WF p n'))
local notation "PP" => MvPolynomial (TV n' k) (KK O)
end Absorb2
section Facts
variable {p n' r k : ℕ} [Fact p.Prime] [NeZero n'] {O : Type} [CommRing O] [IsDomain O] [Algebra (WF p n') O]
  (w : O) (Fr : Frames n' r)
local notation "PP" => MvPolynomial (TV n' k) (KK O)
def bc_St (Fr : Frames n' r) (k : ℕ) : Set (TV n' k) := {v | ¬ IsNormal r v ∧ v.1 ∈ Fr.TT}
end Facts
def bc_RestTail (_D : Formalism.BasicNotions.D7) : Prop :=
  ∀ (p n' r k : ℕ) [Fact p.Prime] [NeZero n'] (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    [Algebra (WF p n') O] (S : UniformizedDVR p O), OHyp p n' O S → CommonHypotheses p n' r k →
  ∀ (Fr : Frames n' r) (L₁ N₁ : ℕ), Fr.Valid L₁ N₁ → ∀ Q : ℕ, TwistBound p Fr Q →
  ∀ g : Matrix (Fin k) (Fin k) (WF p n'), IsGLW g →
  ∀ (ka ka0 : MvPolynomial (TV n' k) (KK O)) (o : ℕ), IsKey p n' S.w n' r Q g ka o ka0 → OnTops Fr ka →
    OnTops Fr ka0 →
    subst p n' O S.w n' r g ka - ka0 ∈ AddSubmonoid.closure
      (bc_gen S.w Fr Q g (fun j : ℕ => subst p n' O S.w n' r g (Del p n' O Fr g (j : ℤ))) (o, 0) 1)
end Formalism.MainNotions.G.WittFrameLocaliserOrders
end
noncomputable section
open MvPolynomial Finset Classical
namespace Formalism.MainNotions.G.WittFrameLocaliserOrders
open Formalism.MainNotions.G Formalism.MainNotions.SourceCleaning
def letterDeterminant (R : Type) [CommRing R] {ι : Type} {r : ℕ} (A : Fin r → ι) : MvPolynomial (ι × Fin r) R :=
  (Matrix.of fun i j : Fin r => (X (A i, j) : MvPolynomial (ι × Fin r) R)).det
def otherVectorDegree {ι : Type} [Fintype ι] {r : ℕ} (LL : Letters ι) (S : Set ι) (A : Fin r → ι) (d : ι → ℕ) : ℕ :=
  ∑ l, if l ∈ S ∧ LL.vec l = true ∧ l ∉ Set.range A then d l else 0
def FieldMultidegreeDivisibility : Prop :=
  ∀ (R : Type) [Field R] (ι : Type) [Fintype ι] (LL : Letters ι) (r : ℕ) [NeZero r] (S : Set ι)
    (A : Fin r → ι), Function.Injective A → (∀ l, A l ∈ S ∧ LL.vec (A l) = true) →
    (∀ (d : ι → ℕ) (G : MvPolynomial (ι × Fin r) R), G ∈ Pol R r d →
      ∀ th : ℤ, (th : WithTop ℤ) ≤ valS LL S G → (otherVectorDegree LL S A d : ℤ) < th →
        (letterDeterminant R A) ^ (th - otherVectorDegree LL S A d).toNat ∣ G) ∧
    (∀ (G H : MvPolynomial (ι × Fin r) R) (m : ℕ), G = (letterDeterminant R A) ^ m * H →
        ∀ S' : Set ι, valS LL S' G ≤ valS LL S' H + ((m : ℤ) : WithTop ℤ))
def multidegreeComponent {R : Type} [CommRing R] {ι : Type} {n : ℕ} (d : ι → ℕ) (G : MvPolynomial (ι × Fin n) R) :
    MvPolynomial (ι × Fin n) R :=
  ∑ m ∈ G.support.filter (fun m => (fun i => multideg m i) = d), monomial m (G.coeff m)
def IntegralToFieldBaseChange : Prop :=
  ∀ (R0 : Type) [CommRing R0] [IsDomain R0] (ι : Type) [Fintype ι] (LL : Letters ι) (n : ℕ) [NeZero n] (S : Set ι)
    (G : MvPolynomial (ι × Fin n) R0),
    valS LL S (MvPolynomial.map (algebraMap R0 (FractionRing R0)) G) = valS LL S G
def ComponentsPreserveValuation : Prop :=
  ∀ (R : Type) [Field R] (ι : Type) [Fintype ι] (LL : Letters ι) (n : ℕ) [NeZero n] (S : Set ι)
    (G : MvPolynomial (ι × Fin n) R) (d : ι → ℕ), valS LL S G ≤ valS LL S (multidegreeComponent d G)
def GaussQuotientIntegral : Prop :=
  ∀ (R0 : Type) [CommRing R0] [IsDomain R0] (ι : Type) [Fintype ι] (r : ℕ) (A : Fin r → ι), Function.Injective A →
    ∀ (n : ℕ) (G : MvPolynomial (ι × Fin r) R0),
      (letterDeterminant (FractionRing R0) A) ^ n ∣ MvPolynomial.map (algebraMap R0 (FractionRing R0)) G →
      (letterDeterminant R0 A) ^ n ∣ G
def letterWeight {ι : Type} {n : ℕ} : ι × Fin n → (ι → ℕ) := fun v => Pi.single v.1 1
def DeterminantCoefficientsUnits : Prop :=
  ∀ (R0 : Type) [CommRing R0] [IsDomain R0] (ι : Type) [Fintype ι] (r : ℕ) (A : Fin r → ι), Function.Injective A →
    letterDeterminant R0 A ≠ 0 ∧ ∀ μ ∈ (letterDeterminant R0 A).support, IsUnit ((letterDeterminant R0 A).coeff μ)
end Formalism.MainNotions.G.WittFrameLocaliserOrders
end
noncomputable section
open MvPolynomial Finset Classical
namespace Formalism.MainNotions.G.WittFrameLocaliserOrders
open Formalism.MainNotions.G Formalism.MainNotions.SourceCleaning
section BaseChange
variable (R0 : Type) [CommRing R0] [IsDomain R0] (n : ℕ)
local notation "K0" => FractionRing R0
def polyRingMap : MvPolynomial (Fin n × Fin n) R0 →+* MvPolynomial (Fin n × Fin n) K0 :=
  MvPolynomial.map (algebraMap R0 K0)
theorem polyRingMap_genericMatrix : (genMat R0 n).map (polyRingMap R0 n) = genMat K0 n := by
  ext a b
  simp [genMat, polyRingMap]
theorem coordinate_embedding_generic_det : polyRingMap R0 n (genMat R0 n).det = (genMat K0 n).det := by
  rw [RingHom.map_det, RingHom.mapMatrix_apply, polyRingMap_genericMatrix]
theorem isUnit_generic_det_image : IsUnit (((algebraMap (MvPolynomial (Fin n × Fin n) K0) (GLCoord K0 n)).comp (polyRingMap R0 n))
    (genMat R0 n).det) := by
  rw [RingHom.comp_apply, coordinate_embedding_generic_det]
  exact IsLocalization.Away.algebraMap_isUnit _
def glCoordRingMap : GLCoord R0 n →+* GLCoord K0 n :=
  IsLocalization.Away.lift (genMat R0 n).det (isUnit_generic_det_image R0 n)
def laurentRingMap : GLLaurent R0 n →+* GLLaurent K0 n := AddMonoidAlgebra.mapRingHom ℤ (glCoordRingMap R0 n)
end BaseChange
end Formalism.MainNotions.G.WittFrameLocaliserOrders
end
noncomputable section
open MvPolynomial Finset Classical
namespace Formalism.MainNotions.G.WittFrameLocaliserOrders
open Formalism.MainNotions.G Formalism.MainNotions.SourceCleaning
def SymbolRealisabilityRemaining (_D : Formalism.BasicNotions.D7) (CLa CD Csz : ℝ) : Prop :=
  ∀ (p n' r K : ℕ) [Fact p.Prime] [NeZero n'] [NeZero r] [NeZero K] (O : Type) [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O] [Algebra (WF p n') O] (S : UniformizedDVR p O), OHyp p n' O S →
    ∀ hH : CommonHypotheses p n' r (r + K),
  ∀ (Fr : Frames n' r) (L₁ N₁ G' : ℕ), Fr.Valid L₁ N₁ → TwistBound p Fr (p ^ G') →
  ∀ (deg : Fin n' → ℕ) (a : ℕ) (Y : ℝ) (c0 c'' cStar : ℕ) (Dd : ℝ),
    HypII CLa CD Csz p Fr (r + K) L₁ N₁ G' deg a Y c0 c'' cStar Dd →
  let c' := cPrime n' r Fr.TT.card c0 c'' cStar
  ∀ g : Matrix (Fin (r + K)) (Fin (r + K)) (WF p n'), IsGLW g →
  ∀ (n : ℕ) (obd : ℤ → ℤ → ℝ) (xi : Fin n → ℤ → SegRing O r K) (dd : ℤ → ℤ → ℕ),
    (∀ (i : Fin n) (j : ℕ), j < Fr.J →
      xi i j ∈ XX' O r K Fr j (fun _ => (mStar p Fr (r + K) N₁ (p ^ G') c' : ℤ))
        (fun x => Bo p Fr deg j x / 2 - sl p Fr deg Y (r + K) j x) (obd j) ∧
      xi i j ∈ restrictSupport O {mm | ∀ x ∈ Fr.letters j, ∑ c : Fin (r + K), mm (x, c) = dd j x}) →
    (∀ j : ℕ, j < Fr.J → ∀ x ∈ Fr.letters j, (Fr.IsW j x ∨ x ∈ Fr.LLset j) →
        |(dd j x : ℝ) - levDeg p Fr deg j x| ≤ levDeg p Fr deg j x / 100) →
  ∀ (mon : Fin n' × Fin (r + K) →₀ ℕ), IsLabel p Fr mon → (∀ v ∈ mon.support, v.1 ∈ Fr.TT) →
  ∀ o : ℕ, (∀ m ∈ (monPh O K p Fr mon xi).support, normDeg r m = o) →
    ∃ (d : Fin n' → ℕ) (m : ℕ) (τ : Fin m → Term n' (r + K) O),
      (∀ i, (τ i).Valid p n' S.w n' r (p ^ G') g ∧ (τ i).InTops Fr ∧ o ≤ (τ i).level ∧
        HasMultideg ((τ i).sym p n' S.w Fr hH.2.2.1 g c' ((2 * p ^ G' + 3) * c') c') d ∧
        HasMultideg ((τ i).raw p n' S.w Fr hH.2.2.1 g c' ((2 * p ^ G' + 3) * c') c') d) ∧
      HasMultideg (MvPolynomial.map (algebraMap O (KK O)) (monPh O K p Fr mon xi)) d ∧
      InWj S.w (C (algebraMap O (KK O) (S.w ^ o)) * MvPolynomial.map (algebraMap O (KK O)) (monPh O K p Fr mon xi) -
        ∑ i, (τ i).sym p n' S.w Fr hH.2.2.1 g c' ((2 * p ^ G' + 3) * c') c') (o + c')
end Formalism.MainNotions.G.WittFrameLocaliserOrders
end
noncomputable section
namespace Formalism.MainNotions.G.WittFrameLocaliserOrders
open Formalism.MainNotions.G Formalism.MainNotions.SourceCleaning
end Formalism.MainNotions.G.WittFrameLocaliserOrders



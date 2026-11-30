-- Prove2me | Definitions.hex_fc.hex_21.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HighestWeightGapBound
-- name    : Development_AbelianVarietyTheory_Proofs_FlagMeasures_HighestWeightGapBound
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-28T14:21:03.43368+00:00
-- url     : https://prove2.me/theorems/fc21fff5-3107-5166-b223-8c900536e6a0
-- title:
--   Highest Weight Gap Bound
-- statement:
--   Definitions and structural lemmas for Highest Weight Gap Bound, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/HighestWeightGapBound.lean

import Mathlib
import Definitions.hex_ee.hex_6a.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ActSingleNeZero
import Definitions.hex_8a.hex_a4.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_EigenfunctionFiniteCoefficients
import Definitions.hex_eb.hex_7f.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_FirstSlotSliceSlotMixedCasimirZero
import Definitions.hex_1f.hex_9c.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_IsCompactInvariantOrthogonalInf
import Definitions.hex_5b.hex_a9.Def_Formalism_RealPlaceAnalysis_FinalF
import Definitions.hex_35.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_DerivedModuleCoefficientsAndStableFlows
import Definitions.hex_f9.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_JetUniquenessAlgebraicStatement
import Theorems.hex_cf.hex_a4.Thm_Formalism_BasicNotions_Loc_GoodCoef_mono
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_4e.hex_1c.Thm_Formalism_REAL_admissibleArrays_apply_mem
import Theorems.hex_60.hex_77.Thm_Formalism_REAL_admissibleArrays_invariant
import Theorems.hex_4a.hex_a0.Thm_Formalism_REAL_cpartMem
import Theorems.hex_27.hex_a3.Thm_Formalism_REAL_expUJ
import Theorems.hex_ef.hex_c7.Thm_Formalism_REAL_isotypicPart_le
import Theorems.hex_ef.hex_31.Thm_Formalism_REAL_rdLin
import Theorems.hex_0d.hex_11.Thm_Formalism_REAL_rdSmooth
import Theorems.hex_1a.hex_86.Thm_GlobalTheory_Jet_Coef_uj_mul
import Theorems.hex_a1.hex_e4.Thm_ReciprocityTheory_Gal_LocalEulerCharAt_restrict
import Theorems.hex_5c.hex_0c.Thm_ReciprocityTheory_Gal_LocalEulerChar_restrict
import Theorems.hex_a4.hex_3e.Thm_ReciprocityTheory_Gal_LocalFinitenessAt_restrict
import Theorems.hex_0f.hex_e4.Thm_ReciprocityTheory_Gal_LocalFiniteness_restrict
import Theorems.hex_90.hex_48.Thm_ReciprocityTheory_Gal_LocalTateDualityAt_restrict
import Theorems.hex_e9.hex_4c.Thm_ReciprocityTheory_Gal_LocalTateDuality_restrict
import Theorems.hex_5d.hex_e8.Thm_ReciprocityTheory_Gal_UnramifiedOrthogonalityAt_restrict
import Theorems.hex_16.hex_c8.Thm_ReciprocityTheory_Gal_UnramifiedOrthogonality_restrict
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
open MeasureTheory Matrix Finset Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants GlobalTheory.Count GlobalTheory.Dec GlobalTheory.DSId GlobalTheory.Jet
open scoped InnerProductSpace ComplexOrder
noncomputable section
namespace GlobalTheory.Jet.Germ
section Words
variable {n : ℕ} {ε : Fin n → Bool}
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace in
theorem smooth_comb {f g : Matrix (Fin n) (Fin n) ℂ → ℂ} (c : ℂ)
    (hf : SmoothOnG ε f) (hg : SmoothOnG ε g) : SmoothOnG ε (fun x => f x + c * g x) := by
  intro g₀ hg₀
  obtain ⟨U, F, hU, hgU, hF, hfF⟩ := hf g₀ hg₀
  obtain ⟨U', G, hU', hgU', hG, hgG⟩ := hg g₀ hg₀
  refine ⟨U ∩ U', fun x => F x + c * G x, hU.inter hU', ⟨hgU, hgU'⟩, ?_, ?_⟩
  · exact (hF.mono Set.inter_subset_left).add (contDiffOn_const.mul (hG.mono Set.inter_subset_right))
  · intro x hx hxJ
    show f x + c * g x = F x + c * G x
    rw [hfF x hx.1 hxJ, hgG x hx.2 hxJ]
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace in
theorem smooth_zero : SmoothOnG ε (fun _ : Matrix (Fin n) (Fin n) ℂ => 0) := fun _ _ => ⟨Set.univ, fun _ => 0, isOpen_univ, Set.mem_univ _, contDiffOn_const, fun _ _ _ => rfl⟩
def smSub (ε : Fin n → Bool) : Submodule ℂ (Matrix (Fin n) (Fin n) ℂ → ℂ) where
  carrier := {f | SmoothOnG ε f}
  add_mem' := fun {f g} hf hg => by
    have := smooth_comb 1 hf hg
    simp only [one_mul] at this
    exact this
  zero_mem' := smooth_zero
  smul_mem' := fun c f hf => by
    have := smooth_comb c smooth_zero hf
    simp only [zero_add] at this
    exact this
theorem eab_smooth {f : Matrix (Fin n) (Fin n) ℂ → ℂ} (hf : SmoothOnG ε f) (a b : Fin n) :
    SmoothOnG ε (Eab ε a b f) := by
  have A := cpartMem n ε (Matrix.single a b 1)
  exact smooth_comb Complex.I (rdSmooth n ε f _ hf A.1) (rdSmooth n ε f _ hf A.2.1)
theorem eword_smooth {f : Matrix (Fin n) (Fin n) ℂ → ℂ} (hf : SmoothOnG ε f) (w : List (Fin n × Fin n)) :
    SmoothOnG ε (Eword ε w f) := by
  induction w with
  | nil => exact hf
  | cons p w ih => exact eab_smooth ih p.1 p.2
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace in
theorem rd_local {f f' : Matrix (Fin n) (Fin n) ℂ → ℂ} {U : Set (Matrix (Fin n) (Fin n) ℂ)} (hU : IsOpen U)
    (h : ∀ x ∈ U, inUJ ε x → f x = f' x) {X : Matrix (Fin n) (Fin n) ℂ} (hX : inG ε X)
    {g : Matrix (Fin n) (Fin n) ℂ} (hg : g ∈ U) (hgJ : inUJ ε g) : Rd X f g = Rd X f' g := by
  have he : Continuous (NormedSpace.exp : Matrix (Fin n) (Fin n) ℂ → Matrix (Fin n) (Fin n) ℂ) := by
    letI R : NormedRing (Matrix (Fin n) (Fin n) ℂ) := Matrix.linftyOpNormedRing
    letI A : NormedAlgebra ℂ (Matrix (Fin n) (Fin n) ℂ) := Matrix.linftyOpNormedAlgebra
    letI G : NormedAddCommGroup (Matrix (Fin n) (Fin n) ℂ) := NonUnitalNormedRing.toNormedAddCommGroup
    letI S : NormedSpace ℂ (Matrix (Fin n) (Fin n) ℂ) := NormedAlgebra.toNormedSpace _
    have C := FiniteDimensional.complete ℂ (Matrix (Fin n) (Fin n) ℂ)
    exact continuous_iff_continuousAt.2 fun x => (@NormedSpace.exp_analytic ℂ _ _ _ _ R A C x).continuousAt
  have hc : Continuous (fun t : ℝ => g * NormedSpace.exp ((t : ℂ) • X)) :=
    continuous_const.mul (he.comp (Complex.continuous_ofReal.smul continuous_const))
  have h0 : g * NormedSpace.exp (((0 : ℝ) : ℂ) • X) ∈ U := by simpa using hg
  have hev : (fun t : ℝ => f (g * NormedSpace.exp ((t : ℂ) • X))) =ᶠ[nhds 0]
      (fun t : ℝ => f' (g * NormedSpace.exp ((t : ℂ) • X))) := by
    filter_upwards [hc.continuousAt.preimage_mem_nhds (hU.mem_nhds h0)] with t ht
    exact h _ ht (Coef.uj_mul hgJ (expUJ n ε X hX t))
  exact hev.deriv_eq
theorem eab_local {f f' : Matrix (Fin n) (Fin n) ℂ → ℂ} {U : Set (Matrix (Fin n) (Fin n) ℂ)} (hU : IsOpen U)
    (h : ∀ x ∈ U, inUJ ε x → f x = f' x) (a b : Fin n) :
    ∀ g ∈ U, inUJ ε g → Eab ε a b f g = Eab ε a b f' g := by
  intro g hg hgJ
  have A := cpartMem n ε (Matrix.single a b 1)
  show Rd _ f g + Complex.I * Rd _ f g = Rd _ f' g + Complex.I * Rd _ f' g
  rw [rd_local hU h A.1 hg hgJ, rd_local hU h A.2.1 hg hgJ]
theorem eword_comb {f f' : Matrix (Fin n) (Fin n) ℂ → ℂ} (hf : SmoothOnG ε f) (hf' : SmoothOnG ε f') (c : ℂ)
    (w : List (Fin n × Fin n)) :
    ∀ g, inUJ ε g → Eword ε w (fun x => f x + c * f' x) g = Eword ε w f g + c * Eword ε w f' g := by
  induction w with
  | nil => intro g _; rfl
  | cons p w ih =>
    intro g hg
    have hE := eab_local (ε := ε) isOpen_univ (fun x _ hx => ih x hx) p.1 p.2 g trivial hg
    show Eab ε p.1 p.2 (Eword ε w _) g = Eab ε p.1 p.2 (Eword ε w f) g + c * Eab ε p.1 p.2 (Eword ε w f') g
    rw [hE]
    have hs1 := eword_smooth hf w
    have hs2 := eword_smooth hf' w
    have A := cpartMem n ε (Matrix.single p.1 p.2 1)
    have r1 := (rdLin n ε _ _ _ _ 0 c g hs1 hs2 A.1 A.1 hg).2.2
    have r2 := (rdLin n ε _ _ _ _ 0 c g hs1 hs2 A.2.1 A.2.1 hg).2.2
    show Rd _ (fun x => Eword ε w f x + c * Eword ε w f' x) g +
        Complex.I * Rd _ (fun x => Eword ε w f x + c * Eword ε w f' x) g =
      (Rd _ (Eword ε w f) g + Complex.I * Rd _ (Eword ε w f) g) +
        c * (Rd _ (Eword ε w f') g + Complex.I * Rd _ (Eword ε w f') g)
    rw [r1, r2]
    ring
theorem inUJ_one : inUJ ε (1 : Matrix (Fin n) (Fin n) ℂ) := by
  show (1 : Matrix (Fin n) (Fin n) ℂ)ᴴ * Jm ε * 1 = Jm ε
  simp
theorem eword_zero (w : List (Fin n × Fin n)) :
    Eword ε w (fun _ : Matrix (Fin n) (Fin n) ℂ => 0) = fun _ => 0 := by
  induction w with
  | nil => rfl
  | cons p w ih =>
    funext g
    show Eab ε p.1 p.2 (Eword ε w fun _ => 0) g = 0
    rw [ih]
    simp [Eab, Ec, Rd]
def dw (ε : Fin n → Bool) (w : List (Fin n × Fin n)) : smSub ε →ₗ[ℂ] ℂ where
  toFun f := Eword ε w f.1 1
  map_add' f f' := by
    have := eword_comb f.2 f'.2 1 w 1 inUJ_one
    simp only [one_mul] at this
    exact this
  map_smul' c f := by
    have := eword_comb smooth_zero f.2 c w 1 inUJ_one
    simp only [zero_add, eword_zero] at this
    exact this
end Words
section Alg
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] {n : ℕ}
def jets (ε : Fin n → Bool) (E : Fin n → Fin n → Module.End ℂ V) (u : V) :
    Submodule ℂ (List (Fin n × Fin n) → V) where
  carrier := {j | (∀ w, j w ∈ kSpan ε E u) ∧ (∀ w c d, ε c = ε d → j ((c, d) :: w) = E c d (j w)) ∧
    ∀ w w' a b c d, j (w ++ (a, b) :: (c, d) :: w') - j (w ++ (c, d) :: (a, b) :: w') =
      (if b = c then j (w ++ (a, d) :: w') else 0) - (if d = a then j (w ++ (c, b) :: w') else 0)}
  add_mem' := fun {j j'} hj hj' => by
    refine ⟨fun w => add_mem (hj.1 w) (hj'.1 w), fun w c d h => ?_, fun w w' a b c d => ?_⟩
    · simp [hj.2.1 w c d h, hj'.2.1 w c d h]
    · have h1 := hj.2.2 w w' a b c d
      have h2 := hj'.2.2 w w' a b c d
      simp only [Pi.add_apply]
      rw [add_sub_add_comm, h1, h2]
      split_ifs <;> abel
  zero_mem' := ⟨fun w => zero_mem _, fun w c d h => by simp, fun w w' a b c d => by simp⟩
  smul_mem' := fun r j hj => by
    refine ⟨fun w => Submodule.smul_mem _ r (hj.1 w), fun w c d h => ?_, fun w w' a b c d => ?_⟩
    · simp [hj.2.1 w c d h]
    · have h1 := hj.2.2 w w' a b c d
      simp only [Pi.smul_apply]
      rw [← smul_sub, h1]
      split_ifs <;> simp [smul_sub]
def shift (ε : Fin n → Bool) (E : Fin n → Fin n → Module.End ℂ V) (u : V) (a b : Fin n) :
    Module.End ℂ (jets ε E u) :=
  (LinearMap.funLeft ℂ V (fun w : List (Fin n × Fin n) => w ++ [(a, b)])).restrict (fun j hj => by
    refine ⟨fun w => hj.1 _, fun w c d h => hj.2.1 (w ++ [(a, b)]) c d h, fun w w' a' b' c d => ?_⟩
    have := hj.2.2 w (w' ++ [(a, b)]) a' b' c d
    simpa [LinearMap.funLeft_apply] using this)
theorem vminus_mem {ε : Fin n → Bool} {E : Fin n → Fin n → Module.End ℂ V} {Λ : Fin n → ℝ} {u : V}
    {G : Arr V n 1} (hG : G ∈ Vminus ε E Λ u) (a b : Fin n) : at1 G a b ∈ kSpan ε E u := admissibleArrays_apply_mem (isotypicPart_le ε (arrE E 1) _ _ (admissibleArrays_invariant ε E u 1) hG) (fun _ => (a, b))
end Alg
section Main
variable {n : ℕ} {ε : Fin n → Bool} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)} {V : Submodule ℂ H} {E : Fin n → Fin n → Module.End ℂ V}
end Main
end GlobalTheory.Jet.Germ



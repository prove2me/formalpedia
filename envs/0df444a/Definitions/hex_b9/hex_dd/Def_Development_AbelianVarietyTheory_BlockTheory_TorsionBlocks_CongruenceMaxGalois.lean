-- Prove2me | Definitions.hex_b9.hex_dd.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_CongruenceMaxGalois
-- name    : Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_CongruenceMaxGalois
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-27T13:36:16.127885+00:00
-- url     : https://prove2.me/theorems/b9dd61b3-8b15-588c-9e02-196c5698dd49
-- title:
--   Congruence Max Galois
-- statement:
--   Definitions and structural lemmas for Congruence Max Galois, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/TorsionBlocks/CongruenceMaxGalois.lean

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_20.hex_14.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientHomNonvanishingBound
import Definitions.hex_59.hex_5d.Def_Formalism_SharpRestriction_LevelLetterCocycles_DataN
import Definitions.hex_30.hex_e9.Def_Formalism_CyclotomicNorms_StatementI
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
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
namespace GlobalTheory.IndefiniteRowSideFullHecke.CongruenceMaxGalois
open NumberField IsDedekindDomain Polynomial Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions.N
def Zbar (l : ℕ) [Fact l.Prime] : Subring (Qbar l) where
  carrier := {x | ‖x‖ ≤ 1}
  mul_mem' := fun {a b} ha hb => by
    simp only [Set.mem_setOf_eq] at *
    rw [norm_mul]; exact mul_le_one₀ ha (norm_nonneg _) hb
  one_mem' := by simp
  add_mem' := fun {a b} ha hb => by
    simp only [Set.mem_setOf_eq] at *
    exact (IsUltrametricDist.norm_add_le_max a b).trans (max_le ha hb)
  zero_mem' := by simp
  neg_mem' := fun {a} ha => by simpa using ha
def CongrMax {l : ℕ} [Fact l.Prime] (a b : Qbar l) : Prop := ‖a - b‖ < 1
def IsReduction {Γ : Type} [Group Γ] [TopologicalSpace Γ] {l a : ℕ} [Fact l.Prime]
    (r : Γ →* GL (Fin a) (Qbar l)) (rb : Γ →* GL (Fin a) (Formalism.CyclotomicNorms.Fbar l)) : Prop :=
  IsSSRep rb ∧ IsOpen (rb.ker : Set Γ) ∧
    ∃ red : Zbar l →+* Formalism.CyclotomicNorms.Fbar l, ∀ g : Γ, ∃ p : (Zbar l)[X],
      p.map (Zbar l).subtype = ((r g : GL (Fin a) (Qbar l)) : Matrix (Fin a) (Fin a) (Qbar l)).charpoly ∧
      p.map red = ((rb g : GL (Fin a) (Formalism.CyclotomicNorms.Fbar l)) :
        Matrix (Fin a) (Fin a) (Formalism.CyclotomicNorms.Fbar l)).charpoly
def IsWildAt {E Ω : Type} [Field E] [Field Ω] [Algebra E Ω] (B : ValuationSubring Ω) (u : G E Ω) : Prop :=
  ∀ y : Ω, y ≠ 0 → B.valuation (u y / y - 1) < 1
def UnramOver {E Ω : Type} [Field E] [NumberField E] [Field Ω] [Algebra E Ω]
    (L : IntermediateField E Ω) (g : ℕ) : Prop :=
  ∀ w ∈ placesOver E g, ∀ B : ValuationSubring Ω, IsPlaceOver (F := E) B w →
    Ine (F := E) B ≤ L.fixingSubgroup
variable (D : D7)
abbrev GalE : Type := G D.host.E D.nd.Om
def IsGaloisRepOf {a : ℕ} (π : D.naut.CG a) (l : ℕ) [Fact l.Prime] (ι : Qbar l ≃+* ℂ)
    (r : GalE D →* GL (Fin a) (Qbar l)) : Prop :=
  Continuous (fun g => ((r g : GL (Fin a) (Qbar l)) : Matrix (Fin a) (Fin a) (Qbar l))) ∧
  IsSSRep r ∧
  ∀ᶠ w in Filter.cofinite, ∀ (B : ValuationSubring D.nd.Om) (φ : GalE D),
    IsPlaceOver (F := D.host.E) B w → IsFrob (F := D.host.E) B (normV w) φ →
    ((r φ : GL (Fin a) (Qbar l)) : Matrix (Fin a) (Fin a) (Qbar l)).charpoly.map ι.toRingHom =
      galPol D.naut (D.naut.lpTw (D.naut.locG π w) ((1 - (a : ℝ)) / 2))
def IsTameLift (k : Fin 2) (v : D.nd.PlG k) (t : GalE D) : Prop :=
  ∃ h u : GalE D, IsWildAt (D.nd.plOm.1 (D.naut.plGw k v)) u ∧
    (t = h * (D.ntypes.tg k v * u) * h⁻¹ ∨
      ∃ c : D.nd.Om ≃+* D.nd.Om, IsCMConjOm D.host.E D.nd.Om c ∧
        ∀ x, t x = c ((h * (D.ntypes.tg k v * u) * h⁻¹) (c.symm x)))
def bracket (k : Fin 2) (x : (ZMod (D.host.g k))ˣ) : ℂ :=
  haveI : Fact (D.host.g k).Prime := ⟨D.host.g_prime k⟩
  D.ntypes.teichC k (algebraMap (ZMod (D.host.g k)) (Formalism.CyclotomicNorms.Fbar (D.host.g k)) (x : ZMod (D.host.g k)))
def IsRowAt (j : ℕ) (σ : D.what₂.FT) : Prop :=
  D.what₂.isot j σ ≠ ⊥ ∨ σ ∈ Set.range D.what₂.ft ∨ σ ∈ Set.range D.what₂.ft0
def IsCuspBaseChange (i : D.nd.Loc) (σ : D.what₂.FT) (π : D.naut.CG D.R.r) : Prop :=
  D.naut.csd π ∧ D.naut.ralg π ∧
    ∀ w, IsSplitPl D.host w → D.naut.locG π w = D.naut.locW i σ w
def ResidIrred (l : ℕ) [Fact l.Prime] (rb : GalE D →* GL (Fin D.R.r) (Formalism.CyclotomicNorms.Fbar l)) : Prop :=
  Formalism.CyclotomicNorms.IrredOn rb ⊤ ∧
  ∀ (L : IntermediateField D.host.E D.nd.Om), FiniteDimensional D.host.E L → IsGalois D.host.E L →
    IsSolvable (L ≃ₐ[D.host.E] L) →
    ∀ k : Fin 2, l ∉ Formalism.CyclotomicNorms.BB D.R.r (D.host.g k) → UnramOver L (D.host.g k) →
      Formalism.CyclotomicNorms.IrredOn rb L.fixingSubgroup
def TameAvoids (l : ℕ) [Fact l.Prime] (ι : Qbar l ≃+* ℂ) (r : GalE D →* GL (Fin D.R.r) (Qbar l)) : Prop :=
  ∀ k : Fin 2, l ≠ D.host.g k → ∀ (v : D.nd.PlG k) (t : GalE D), IsTameLift D k v t →
    ∀ (j : Fin D.R.m) (α : Qbar l),
      ((r t : GL (Fin D.R.r) (Qbar l)) : Matrix (Fin D.R.r) (Fin D.R.r) (Qbar l)).charpoly.IsRoot α →
      ¬ CongrMax α (ι.symm (bracket D k (D.nd.chiT k v j))) ∧
      ¬ CongrMax α (ι.symm (bracket D k (D.nd.chiT k v j)⁻¹))
def GoodRowIrreducibility : Prop :=
  Disjoint (Formalism.CyclotomicNorms.BB D.R.r (D.host.g 0)) (Formalism.CyclotomicNorms.BB D.R.r (D.host.g 1)) →
  ∀ (i : D.nd.Loc) (σ : D.what₂.FT), IsRowAt D (D.nd.j i) σ → D.nd.goodRow σ →
    ∃ π : D.naut.CG D.R.r, IsCuspBaseChange D i σ π ∧
      ∀ (l : ℕ) [Fact l.Prime] (ι : Qbar l ≃+* ℂ),
        (∃ r rb, IsGaloisRepOf D π l ι r ∧ IsReduction r rb) ∧
        ∀ r, IsGaloisRepOf D π l ι r →
          (∀ rb, IsReduction r rb → ResidIrred D l rb) ∧ TameAvoids D l ι r
end GlobalTheory.IndefiniteRowSideFullHecke.CongruenceMaxGalois
end



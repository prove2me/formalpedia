-- Prove2me | Definitions.hex_84.hex_5e.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_NontrivialOfIrreducible
-- name    : Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_NontrivialOfIrreducible
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-28T13:39:55.838222+00:00
-- url     : https://prove2.me/theorems/845e036b-07db-4d8b-9660-7de917091c4a
-- title:
--   Nontrivial Of Irreducible
-- statement:
--   Definitions and structural lemmas for Nontrivial Of Irreducible, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/TwistedTraceFormula/NontrivialOfIrreducible.lean

import Mathlib
import Definitions.hex_50.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsSubquotientDetRepParInd
import Definitions.hex_8f.hex_b8.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_NotInSupportOfSubsingleton
import Definitions.hex_3c.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_JhMultSubAddQuot
import Theorems.hex_da.hex_3f.Thm_Formalism_FrobeniusOrbits_Group_ind
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c5.hex_6e.Thm_Formalism_MainNotions_G_EpDef_lt
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_6b.hex_9c.Thm_GlobalTheory_JHMult_jhMult_exact
import Theorems.hex_3c.hex_b2.Thm_GlobalTheory_JHMult_jhMult_ne_zero_iff
import Theorems.hex_f7.hex_10.Thm_GlobalTheory_JHMult_step_iff
import Theorems.hex_5e.hex_af.Thm_GlobalTheory_JHMult_step_map
import Theorems.hex_a5.hex_d4.Thm_GlobalTheory_JHMult_subMap_mono
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_51.hex_79.Thm_GlobalTheory_SmGL_IsSubquotient_refl
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_d4.hex_f7.Thm_GlobalTheory_SmGL_isIrreducible_ofChar
import Theorems.hex_be.hex_b3.Thm_GlobalTheory_SmGL_isSmooth_ofChar_iff
import Theorems.hex_4a.hex_de.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_e_cd4c86133218
import Theorems.hex_23.hex_10.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_f_95382bea84da
import Theorems.hex_5e.hex_7e.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_k_8a59f7856bba
import Theorems.hex_cd.hex_a5.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_m_92f5719d2794
import Theorems.hex_b6.hex_ed.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_n_ddfb24727e1c
import Theorems.hex_69.hex_0e.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_order_e93fa31b6760
import Theorems.hex_71.hex_6c.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_r_6b0f69a7b59a
import Theorems.hex_b7.hex_d0.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_rankComplement_9cb33f905537
import Theorems.hex_e9.hex_ef.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_t_ec1b9c4ed304
import Theorems.hex_3c.hex_4d.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_vertexCount_b44560ac9584
import Theorems.hex_a7.hex_79.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_wittIndex_e86ea14fff7c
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
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_e_cd4c86133218
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_f_95382bea84da
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_k_8a59f7856bba
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_m_92f5719d2794
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_n_ddfb24727e1c
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_order_e93fa31b6760
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_r_6b0f69a7b59a
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_rankComplement_9cb33f905537
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_t_ec1b9c4ed304
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_vertexCount_b44560ac9584
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_wittIndex_e86ea14fff7c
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
open GlobalTheory.PRep GlobalTheory.JHMult
namespace GlobalTheory.SmGL
section General
variable {F G V W U : Type} [Field F] [Group G] [AddCommGroup V] [Module F V]
  [AddCommGroup W] [Module F W] [AddCommGroup U] [Module F U]
theorem jhMult_congr_right (σ : Representation F G W) {ρ : Representation F G V}
    {τ : Representation F G U} (φ : ρ.Equiv τ) : jhMult σ ρ = jhMult σ τ := by
  have key : ∀ {V U : Type} [AddCommGroup V] [Module F V] [AddCommGroup U] [Module F U]
      {ρ : Representation F G V} {τ : Representation F G U} (φ : ρ.Equiv τ) (r : ℕ),
      OccursTimes σ ρ r → OccursTimes σ τ r := fun φ r ⟨S, T, h1, h2, h3⟩ =>
    ⟨fun i => subMap φ.toIntertwiningMap (S i), fun i => subMap φ.toIntertwiningMap (T i),
      fun i => subMap_mono _ (h1 i), fun i j h => subMap_mono _ (h2 i j h),
      fun i => step_iff.2 (step_map _ φ.injective (step_iff.1 (h3 i)))⟩
  have : ∀ r, OccursTimes σ ρ r ↔ OccursTimes σ τ r := fun r => ⟨key φ r, key φ.symm r⟩
  simp only [jhMult, this]
theorem nontrivial_of_irreducible {σ : Representation F G W} (h : σ.IsIrreducible) : Nontrivial W := by
  by_contra hW
  rw [not_nontrivial_iff_subsingleton] at hW
  exact (bot_ne_top : (⊥ : Subrepresentation σ) ≠ ⊤)
    (Subrepresentation.toSubmodule_injective (Subsingleton.elim _ _))
theorem IsSubquotient.nonempty_equiv {σ : Representation F G W} {ρ : Representation F G V}
    (h : IsSubquotient σ ρ) (hσ : σ.IsIrreducible) (hρ : ρ.IsIrreducible) : Nonempty (ρ.Equiv σ) := by
  obtain ⟨S, f, hf⟩ := h
  have := nontrivial_of_irreducible hσ
  obtain ⟨w, hw⟩ := exists_ne (0 : W)
  obtain ⟨v, rfl⟩ := hf w
  rcases eq_bot_or_eq_top S with rfl | rfl
  · exact absurd (by rw [show v = 0 from Subtype.ext v.2, map_zero]) hw
  let j : ρ.IntertwiningMap (⊤ : Subrepresentation ρ).toRepresentation :=
    ⟨LinearMap.codRestrict _ LinearMap.id (fun _ => trivial), fun _ => rfl⟩
  have hs : Function.Surjective (f.comp j) := fun w => by
    obtain ⟨u, rfl⟩ := hf w
    exact ⟨u.1, rfl⟩
  have hi : Function.Injective (f.comp j) := by
    refine (injective_iff_map_eq_zero _).2 fun x hx => ?_
    rcases eq_bot_or_eq_top (f.comp j).ker with h | h
    · have : x ∈ (f.comp j).ker := hx
      rw [h] at this
      exact this
    · have : v.1 ∈ (f.comp j).ker := by rw [h]; trivial
      exact absurd this hw
  exact ⟨.mk (LinearEquiv.ofBijective (f.comp j).toLinearMap ⟨hi, hs⟩) (f.comp j).isIntertwining'⟩
theorem isIrreducible_subQuot {ρ : Representation F G V} {S T : Subrepresentation ρ} (h : T ⋖ S) :
    (subQuot S T).IsIrreducible := by
  let ι : S.toRepresentation.IntertwiningMap ρ := ⟨S.toSubmodule.subtype, fun _ => rfl⟩
  let p : S.toRepresentation.IntertwiningMap (subQuot S T) := ⟨Submodule.mkQ _, fun _ => rfl⟩
  have hp : ∀ v, p v = 0 ↔ v.1 ∈ T.toSubmodule := fun v => Submodule.Quotient.mk_eq_zero _
  have : Nontrivial (Subrepresentation (subQuot S T)) := ⟨⊥, ⊤, fun h' => h.lt.not_ge fun v hv => by
    have : p ⟨v, hv⟩ ∈ (⊥ : Subrepresentation (subQuot S T)).toSubmodule := by rw [h']; trivial
    exact (hp _).1 this⟩
  refine ⟨fun R => ?_⟩
  have h1 : T ≤ subMap ι (subComap p R) := fun v hv =>
    ⟨⟨v, h.le hv⟩, by
      show p _ ∈ R.toSubmodule
      rw [(hp _).2 hv]; exact zero_mem _, rfl⟩
  have h2 : subMap ι (subComap p R) ≤ S := by
    rintro _ ⟨v, -, rfl⟩
    exact v.2
  rcases h.eq_or_eq h1 h2 with h3 | h3
  · left
    refine le_antisymm (fun x hx => ?_) bot_le
    obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    have : v.1 ∈ (subMap ι (subComap p R)).toSubmodule := ⟨v, hx, rfl⟩
    rw [h3] at this
    exact (hp v).2 this
  · right
    refine le_antisymm le_top (fun x _ => ?_)
    obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    have : v.1 ∈ (subMap ι (subComap p R)).toSubmodule := by rw [h3]; exact v.2
    obtain ⟨u, hu, huv⟩ := this
    obtain rfl : u = v := Subtype.ext huv
    exact hu
theorem jhMult_of_le {σ : Representation F G W} (hσ : σ.IsIrreducible) {ρ : Representation F G V}
    {S T : Subrepresentation ρ} (h : T ≤ S) :
    jhMult σ S.toRepresentation = jhMult σ T.toRepresentation + jhMult σ (subQuot S T) := by
  let ι : T.toRepresentation.IntertwiningMap S.toRepresentation :=
    ⟨Submodule.inclusion h, fun _ => rfl⟩
  let p : S.toRepresentation.IntertwiningMap (subQuot S T) := ⟨Submodule.mkQ _, fun _ => rfl⟩
  have hp : ∀ v, p v = 0 ↔ v.1 ∈ T.toSubmodule := fun v => Submodule.Quotient.mk_eq_zero _
  exact jhMult_exact ι p hσ (Submodule.inclusion_injective h) (Submodule.Quotient.mk_surjective _)
    (fun u => (hp _).2 u.2) fun v hv => ⟨⟨v.1, (hp v).1 hv⟩, rfl⟩
def topEquiv (ρ : Representation F G V) : (⊤ : Subrepresentation ρ).toRepresentation.Equiv ρ :=
  .mk Submodule.topEquiv fun _ => rfl
theorem jhMult_of_subsingleton [Subsingleton V] {σ : Representation F G W} (hσ : σ.IsIrreducible)
    (ρ : Representation F G V) : jhMult σ ρ = 0 := by
  by_contra h
  obtain ⟨S, f, hf⟩ := jhMult_ne_zero_iff.1 h
  have := nontrivial_of_irreducible hσ
  exact not_subsingleton W hf.subsingleton
end General
section Groth
variable (G : Type) [Group G] [TopologicalSpace G]
structure IrrRep : Type 1 where

  V : Type
  [acg : AddCommGroup V]
  [mod : Module ℂ V]

  ρ : Representation ℂ G V
  smooth : IsSmooth ρ
  irr : ρ.IsIrreducible
attribute [instance] IrrRep.acg IrrRep.mod
def IrrRep.ofChar {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] (χ : G →* ℂˣ)
    (h : IsSmoothChar χ) : IrrRep G :=
  ⟨ℂ, SmGL.ofChar χ, (isSmooth_ofChar_iff χ).2 h, isIrreducible_ofChar χ⟩
instance IrrRep.setoid : Setoid (IrrRep G) where
  r σ τ := Nonempty (σ.ρ.Equiv τ.ρ)
  iseqv := ⟨fun _ => ⟨.refl _⟩, fun ⟨φ⟩ => ⟨φ.symm⟩, fun ⟨φ⟩ ⟨ψ⟩ => ⟨φ.trans ψ⟩⟩
def IrrCl : Type 1 := Quotient (IrrRep.setoid G)
abbrev Groth : Type 1 := IrrCl G →₀ ℤ
variable {G} {V W U : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [AddCommGroup U] [Module ℂ U]
def IrrRep.cl (σ : IrrRep G) : IrrCl G := Quotient.mk _ σ
theorem IrrRep.cl_eq_iff {σ τ : IrrRep G} : σ.cl = τ.cl ↔ Nonempty (σ.ρ.Equiv τ.ρ) := Quotient.eq
def IrrCl.rep (c : IrrCl G) : IrrRep G := Quotient.out c
@[simp] theorem IrrCl.cl_rep (c : IrrCl G) : c.rep.cl = c := Quotient.out_eq c
theorem finite_constituents {π : Representation ℂ G V} (h : HasFiniteLength π) :
    {c : IrrCl G | jhMult c.rep.ρ π ≠ 0}.Finite := by
  have φ := Subrepresentation.subrepresentationSubmoduleOrderIso (ρ := π)
  obtain ⟨_, _⟩ := isFiniteLength_iff_isNoetherian_isArtinian.1 h
  have : WellFoundedGT (Subrepresentation π) := φ.toOrderEmbedding.wellFoundedGT
  have : WellFoundedLT (Subrepresentation π) := φ.toOrderEmbedding.wellFoundedLT
  have key : ∀ S : Subrepresentation π,
      {c : IrrCl G | jhMult c.rep.ρ S.toRepresentation ≠ 0}.Finite := by
    intro S
    induction S using WellFoundedLT.induction with
    | ind S ih =>
    rcases eq_or_ne S ⊥ with rfl | hS
    · have : Subsingleton (⊥ : Subrepresentation π).toSubmodule :=
        inferInstanceAs (Subsingleton (⊥ : Submodule ℂ V))
      simp [jhMult_of_subsingleton (IrrRep.irr _)]
    obtain ⟨T, -, hT⟩ := exists_le_covBy_of_lt (bot_lt_iff_ne_bot.2 hS)
    have h2 : {c : IrrCl G | jhMult c.rep.ρ (subQuot S T) ≠ 0}.Subsingleton := fun c hc d hd => by
      obtain ⟨a⟩ := (jhMult_ne_zero_iff.1 hc).nonempty_equiv c.rep.irr (isIrreducible_subQuot hT)
      obtain ⟨b⟩ := (jhMult_ne_zero_iff.1 hd).nonempty_equiv d.rep.irr (isIrreducible_subQuot hT)
      rw [← c.cl_rep, ← d.cl_rep]
      exact IrrRep.cl_eq_iff.2 ⟨a.symm.trans b⟩
    refine ((ih T hT.lt).union h2.finite).subset fun c hc => ?_
    by_contra hn
    simp only [Set.mem_union, Set.mem_setOf_eq, not_or, not_not] at hn
    exact hc (by rw [jhMult_of_le c.rep.irr hT.le, hn.1, hn.2, add_zero])
  simpa only [jhMult_congr_right _ (topEquiv π)] using key ⊤
def cls (π : Representation ℂ G V) (h : HasFiniteLength π) : Groth G :=
  Finsupp.ofSupportFinite (fun c => ((jhMult c.rep.ρ π).toNat : ℤ))
    ((finite_constituents h).subset fun c hc h0 => hc (by simp [h0]))
end Groth
end GlobalTheory.SmGL



-- Prove2me | solution 1 for GlobalTheory.AdTh.SplitClass.exists_reps
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T23:30:17.934489+00:00
-- url     : https://prove2.me/submissions/566657d8-fdbd-48af-87c3-af3b9372ef81

import Mathlib
import Definitions.hex_56.hex_01.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PerCEmb
import Definitions.hex_b0.hex_d1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MarkAd
import Definitions.hex_d5.hex_31.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CplxOfFrame
import Definitions.hex_01.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinTensAlgebraMap
import Definitions.hex_92.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProjAGphiEqSum
import Definitions.hex_6c.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaReadingLinearInjectiveAtOrthonormalFrame
import Definitions.hex_d3.hex_66.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HxTranslateExponent
import Definitions.hex_bb.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GenMapTranspose
import Definitions.hex_c4.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_OmVacuumEqSplitFacSmulSum
import Definitions.hex_12.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilDatumSplitPlaceReadsThetaClassically
import Theorems.hex_6a.hex_b4.Thm_Formalism_DivisionValues_DivisorInequalityBounds_image_eq
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_22.hex_b5.Thm_GlobalTheory_ArcQ_ThMul_trans
import Theorems.hex_ec.hex_67.Thm_GlobalTheory_IsSiegel_mk
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix Complex MeasureTheory IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD GlobalTheory GlobalTheory.ThFr GlobalTheory.Dict GlobalTheory.AdTh
open GlobalTheory.SW hiding Level IsSB
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum
open scoped TensorProduct Classical ComplexConjugate
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.AdTh GlobalTheory.AdTh.SplitClass
open GlobalTheory.SplitScalar
variable {D : D7} {ψ : AddChar (AF D.host.F) ℂ} {S T : HSp D}
namespace GlobalTheory.AdTh.SplitClass
theorem _root_.solution {G ι : Type} [AddCommGroup G] (Λ : AddSubgroup G) (P : G → Prop) (s : Finset ι) (a : ι → G)
    (h : ∀ u, P u → ∃ i ∈ s, u - a i ∈ Λ) :
    ∃ R : Finset G, (∀ u ∈ R, P u) ∧ ∀ u, P u → ∃! v, v ∈ R ∧ u - v ∈ Λ := by
  have hfin : (QuotientAddGroup.mk '' {u | P u} : Set (G ⧸ Λ)).Finite := by
    refine ((s.finite_toSet).image fun i => (QuotientAddGroup.mk (a i) : G ⧸ Λ)).subset ?_
    rintro _ ⟨u, hu, rfl⟩
    obtain ⟨i, hi, h⟩ := h u hu
    exact ⟨i, hi, (QuotientAddGroup.eq_iff_sub_mem.2 h).symm⟩
  obtain ⟨t, ht, hb⟩ := Set.exists_subset_bijOn {u | P u} (QuotientAddGroup.mk : G → G ⧸ Λ)
  have htf : t.Finite := Set.Finite.of_finite_image (hb.image_eq ▸ hfin) hb.injOn
  refine ⟨htf.toFinset, fun u hu => ht (htf.mem_toFinset.1 hu), fun u hu => ?_⟩
  obtain ⟨v, hv, h⟩ := hb.surjOn ⟨u, hu, rfl⟩
  refine ⟨v, ⟨htf.mem_toFinset.2 hv, QuotientAddGroup.eq_iff_sub_mem.1 h.symm⟩, fun v' hv' => ?_⟩
  exact hb.injOn (htf.mem_toFinset.1 hv'.1) hv ((QuotientAddGroup.eq_iff_sub_mem.2 hv'.2).symm.trans h.symm)
end GlobalTheory.AdTh.SplitClass

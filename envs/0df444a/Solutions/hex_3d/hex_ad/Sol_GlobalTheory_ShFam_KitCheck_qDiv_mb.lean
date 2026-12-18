-- Prove2me | solution 1 for GlobalTheory.ShFam.KitCheck.qDiv_mb
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T21:15:14.535529+00:00
-- url     : https://prove2.me/submissions/37ded0ac-25df-4454-bbdd-ce480fe40fa9

import Mathlib
import Definitions.hex_3c.hex_a3.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsKitWithKitWith
import Definitions.hex_12.hex_2c.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_SSupCompSecId
import Definitions.hex_8e.hex_7d.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ReferenceMetricMulDualEqOne
import Definitions.hex_79.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FlagNonempty
import Definitions.hex_9f.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NonemptyToroidalBoundaryDataOfSncStatement
import Definitions.hex_31.hex_99.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsBoundaryOfTorusDataStatement
import Definitions.hex_e3.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsAt
import Definitions.hex_90.hex_24.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NatCastMemNonunitsOfInduces
import Definitions.hex_74.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsBettiOfFlatStatement
import Definitions.hex_e4.hex_58.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FlatSectionIsFlatStatement
import Definitions.hex_5b.hex_a3.Def_Formalism_SharpRestriction_Divisibility_PlaceRankTwoOne
import Definitions.hex_93.hex_d6.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_NotMemPlaceholder
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_4e.hex_16.Thm_GlobalTheory_ShFam_PolDat_eff_bd
import Theorems.hex_ed.hex_cd.Thm_GlobalTheory_ShFam_PolDat_mem_supp_bd
import Theorems.hex_ae.hex_80.Thm_GlobalTheory_ShFam_PolDat_qDiv_mbarQ
import Theorems.hex_bb.hex_05.Thm_GlobalTheory_ShFam_mbarOf_cast
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.L2.Geo
open GlobalTheory.Toroidal GlobalTheory.TrueGeo GlobalTheory.LocM GlobalTheory.ShFam.Pad GlobalTheory.ProjVar GlobalTheory.Cartier
open GlobalTheory GlobalTheory.ShFam GlobalTheory.ShFam.KitCheck
variable {D : D7}
variable {st : StFams D} {A : Amb D} {N j : ℕ} {S : Sig A N j} {κ : Lv A} {s : FinalTheorems S κ} {L : CmList A} {jC : JC D}
namespace GlobalTheory.ShFam.KitCheck
theorem _root_.solution {k : KitT s L jC} {d : s.Comp → D.what₂.Tau → ℝ} (h : IsKitOf st A N j S κ s L jC k d) :
    ∃ bd : ∀ c, (k.Φ.C c).Y.Dv, (∀ c, (bd c).Eff ∧ ∀ y, y ∈ (bd c).supp ↔ (k.Φ.C c).π y ∈ genBd s.T.Z) ∧
      ∀ (B : ℝ) (u : D.what₂.Tau → Fin N → ℚ) (r : ℚ), 0 < r → ∀ c,
        qDiv (k.Mb B (fun τ i => u τ i) r c) = qL k.Φ c u - r ⊗ₜ bd c := by
  obtain ⟨x, P, _, _, _, h⟩ := h
  refine ⟨P.bd, fun c => ⟨P.eff_bd c, P.mem_supp_bd c⟩, fun B u r hr c => ?_⟩
  rw [h.mb, mbarOf_cast P B u hr, P.qDiv_mbarQ]
end GlobalTheory.ShFam.KitCheck

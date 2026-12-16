-- Prove2me | solution 1 for GlobalTheory.CompAdds.adds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T18:08:52.766843+00:00
-- url     : https://prove2.me/submissions/85e3994f-faa4-437b-8510-f63dc6f2d282

import Definitions.hex_97.hex_7f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MulSmulIdemMem
import Definitions.hex_06.hex_16.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_ComponentMassSum
import Definitions.hex_e9.hex_9c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsHomogeneousCompIdeal
import Definitions.hex_fc.hex_45.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSmulMemOfMemSpan
import Definitions.hex_3c.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InnerRealizeEqZero
import Definitions.hex_8c.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasGramComp
import Definitions.hex_8e.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DegScale
import Definitions.hex_2f.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BlockDiagonalMulVecApply
import Definitions.hex_b0.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ComponentRanksDegreesAddWithMasses
import Theorems.hex_aa.hex_ec.Thm_GlobalTheory_CompAdds_totallyComplex
import Theorems.hex_4b.hex_5e.Thm_GlobalTheory_CompAdds_hasGram_normRes
import Theorems.hex_d9.hex_c7.Thm_GlobalTheory_CompAdds_goodW_of
import Theorems.hex_76.hex_e4.Thm_GlobalTheory_CompAdds_mass_pos
import Theorems.hex_ff.hex_9e.Thm_GlobalTheory_CompAdds_degRes_eq
import Theorems.hex_d8.hex_d6.Thm_GlobalTheory_CompAdds_sums
import Theorems.hex_21.hex_54.Thm_Formalism_L2_Pj_CompFin_finite_comp
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_e7.hex_77.Thm_GlobalTheory_HSApp_goodOn_of_goodW
import Theorems.hex_00.hex_5f.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ComponentMassSum_finite_comp
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.L2.Pj Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta GlobalTheory.AllWt GlobalTheory.FlatLine GlobalTheory.FlatTw GlobalTheory.IndefiniteRowSideFullHecke.ComponentMassSum
set_option synthInstance.maxHeartbeats 400000
noncomputable section
open GlobalTheory GlobalTheory.CompAdds
variable {D : D7} {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host D.host.E} {Dw : Datum H} {l : Level H} {Xo : Moduli Dw l}
  {c : Coeff l} {r : ℕ} (U : ∀ σ : c.F →+* ℂ, Unf Xo c σ r) (V : (c.F →+* ℂ) → HSp D)
  (dict : ∀ σ, GA D (V σ) → Σ k, Frame ((U σ).X k).Ψ r)
variable {U V dict} {G : WTZ D.host.E}
namespace GlobalTheory.CompAdds
theorem _root_.solution : ∀ (D : D7) (H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host D.host.E) (Dw : Datum H) (l : Level H)
    (Xo : Moduli Dw l) (c : Coeff l) (r : ℕ) (U : ∀ σ : c.F →+* ℂ, Unf Xo c σ r) (V : (c.F →+* ℂ) → HSp D)
    (dict : ∀ σ, GA D (V σ) → Σ k, Frame ((U σ).X k).Ψ r) (G : WTZ D.host.E),
    Splits U G → Orthogonal U V dict G → Adds U V dict G := by
  intro D H Dw l Xo c r U V dict G hS hO
  haveI : Finite (Comp Xo c) := CompFin.finite_comp Xo c
  letI := Fintype.ofFinite (Comp Xo c)
  haveI : IsTotallyComplex c.F := totallyComplex c
  refine ⟨⟨fun h Z => GlobalTheory.HSApp.goodOn_of_goodW U (xiR D) V dict Z G h, goodW_of hS hO⟩, fun hW => ?_⟩
  have hOn : ∀ Z, GoodOn U (xiR D) V dict Z G := fun Z => GlobalTheory.HSApp.goodOn_of_goodW U (xiR D) V dict Z G hW
  have hRes : ∀ Z, HasGram (normRes U V dict Z G) := fun Z => hasGram_normRes U V dict Z G (hOn Z).1
  obtain ⟨hs1, hs2⟩ := sums hS hO hW hOn
  refine ⟨hRes, hs1, hs2, fun Z => mass_pos hO Z (hRes Z), ?_⟩
  rw [hs2]
  exact finsum_congr fun Z => degRes_eq hO Z (hRes Z) (hOn Z).2.1
end GlobalTheory.CompAdds

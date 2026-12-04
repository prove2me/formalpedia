-- Prove2me | solution 1 for GlobalTheory.GoodLat.Road.jMemL2_congr_datum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T10:16:21.541507+00:00
-- url     : https://prove2.me/submissions/7458e0a9-0836-4fdf-8c73-9385539047f6

import Mathlib
import Definitions.hex_7d.hex_aa.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_CuspLatticeAnyLevel
import Definitions.hex_8e.hex_26.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SupremumLattice
import Definitions.hex_45.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LMLatOfLIntegral
import Definitions.hex_dd.hex_20.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MLatAnyLevelOfFullLattice
import Theorems.hex_cf.hex_0f.Thm_GlobalTheory_GoodLat_Road_muQ1_congr_datum
import Theorems.hex_37.hex_77.Thm_GlobalTheory_GoodLat_Road_norm_toLp_congr

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.GoodLat GlobalTheory.GoodLat.Road
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.IndefR.Arith Formalism.IndefR.FWT
open GlobalTheory.IndefiniteRowSideFullHecke.GoodBasisCentralIdempotents GlobalTheory.IndefiniteRowSideFullHecke.SupremumLattice
variable {D : D7} {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ} {Comp : Type} (V : TH.HSp D)
  {K : Type} [Field K] {C : Type} [AddCommGroup C] [Module K C] (σ : K →+* ℂ)
  {X : Comp → ReciprocityTheory.ChartRestriction.G.FD.Data E r} (rd : C →ₛₗ[σ] FDSec X)
  (dict : Formalism.L2.Theta.GA D V → Σ c, ReciprocityTheory.ChartRestriction.G.FD.Frame (X c).Ψ r) (mu : Formalism.L2.Theta.GA D V → ℂ)
namespace GlobalTheory.GoodLat.Road
theorem _root_.solution (h : JMemL2 (D := D) V σ rd dict mu) (h' : JMemL2 (D := kapRec D) V σ rd dict mu)
    (hd : L2Definite (D := D) V σ rd dict mu h) : L2Definite (D := kapRec D) V σ rd dict mu h' := fun f h0 =>
  hd f ((norm_toLp_congr (φ := jFn (D := D) V σ rd dict mu f) (muQ1_congr_datum D V) (h' f) (h f)).symm.trans h0)
end GlobalTheory.GoodLat.Road

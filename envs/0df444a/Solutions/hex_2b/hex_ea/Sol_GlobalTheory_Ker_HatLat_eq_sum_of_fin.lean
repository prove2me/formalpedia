-- Prove2me | solution 1 for GlobalTheory.Ker.HatLat.eq_sum_of_fin
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-30T16:01:47.296995+00:00
-- url     : https://prove2.me/submissions/de5b299c-09e1-423d-8caf-b1e901bba537

import Mathlib
import Definitions.hex_5b.hex_31.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsWeakOfDatum
import Definitions.hex_47.hex_16.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsHeatZero
import Definitions.hex_fa.hex_54.Def_Development_AbelianVarietyTheory_Definitions_ExistenceOfLattices_SmulBasisMemHatIff
import Definitions.hex_75.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_AddNsmulResidueAssoc
import Definitions.hex_c1.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_IsOpenNsmulCompletedHomLatticeFiniteAdelic
import Definitions.hex_b0.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ExistsCompactLatticeStabilizerBoundedReal
import Definitions.hex_b8.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_CompletedTensorLatticeStrongApproxOpenCompact
import Theorems.hex_e3.hex_8a.Thm_GlobalTheory_Ker_HatLat_sum_fT
import Theorems.hex_6f.hex_23.Thm_GlobalTheory_Ker_HatLat_eq_sum_coord
import Theorems.hex_1b.hex_97.Thm_GlobalTheory_Ker_HatLat_fst_coord
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.L2.Pj MeasureTheory IsDedekindDomain NumberField Matrix Complex
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD GlobalTheory GlobalTheory.ThFr GlobalTheory.Ker
open GlobalTheory.SW hiding Level
open scoped TensorProduct ComplexConjugate Real Classical Topology
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.Ker GlobalTheory.Ker.HatLat
variable (F : Type) [Field F] [NumberField F] {E : Type} [Field E] [NumberField E] [Algebra F E] {n r : ℕ}
variable {F}
omit [NumberField E]
variable {d : ℕ} (b : Module.Basis (Fin d) F E)
namespace GlobalTheory.Ker.HatLat
theorem _root_.solution {w : Matrix (Fin r) (Fin n) (AF F ⊗[F] E)} (hw : w.map (infG F E) = 0) :
    w = ∑ p, fT F (co b p w) (sgl b p) := by
  refine Matrix.ext fun a k => ?_
  rw [sum_fT]
  conv_lhs => rw [eq_sum_coord b (w a k)]
  refine Finset.sum_congr rfl fun j _ => ?_
  congr 1
  refine Prod.ext ?_ rfl
  have h : infG F E (w a k) = 0 := congrFun (congrFun hw a) k
  have := fst_coord b (w a k) j
  rw [h, LinearEquiv.map_zero] at this
  exact this
end GlobalTheory.Ker.HatLat

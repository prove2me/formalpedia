-- Prove2me | solution 1 for PositivityTheory.Groth.class_additive_exact
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T20:17:48.152102+00:00
-- url     : https://prove2.me/submissions/3a3a66f3-c978-4ae5-bf97-41f0273b67af

import Definitions.hex_9e.hex_17.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_GrothendieckRingPolynomial_ProdList
import Definitions.hex_16.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ParabolicProductHasFiniteLengthGL
import Definitions.hex_56.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsEquivProdIrrTw
import Definitions.hex_42.hex_7d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SegmentRepSplitIntertwiner
import Definitions.hex_8f.hex_c7.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_BernsteinZelevinskyFiniteness
import Definitions.hex_d7.hex_65.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_GrothendieckRingPolynomial_ClassProductIrreducibleLeft
import Theorems.hex_86.hex_31.Thm_PositivityTheory_Groth_class_eq_finite_length_class
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_a6.hex_8d.Thm_GlobalTheory_JacquetBlocks_hasFiniteLength_of_surjective
import Theorems.hex_20.hex_87.Thm_GlobalTheory_ProdLength_hasFiniteLength_of_injective
import Theorems.hex_1f.hex_46.Thm_GlobalTheory_SmGL_cls_exact
import Theorems.hex_7a.hex_49.Thm_GroundTheory_Automorphic_hasFiniteLength_of_injective
import Theorems.hex_59.hex_85.Thm_GroundTheory_Automorphic_hasFiniteLength_of_surjective


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.JHMult
set_option synthInstance.maxHeartbeats 400000
set_option linter.unusedSectionVars false
open PositivityTheory PositivityTheory.Groth
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
variable {N : ℕ} {U V W : Type} [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup W] [Module ℂ W]
namespace PositivityTheory.Groth
theorem _root_.solution {α : Representation ℂ (GL (Fin N) k) U} {β : Representation ℂ (GL (Fin N) k) V}
    {γ : Representation ℂ (GL (Fin N) k) W} (i : α.IntertwiningMap β) (q : β.IntertwiningMap γ)
    (hi : Function.Injective i) (hq : Function.Surjective q) (he : Function.Exact i q)
    (h : HasFiniteLength β) : cl0 β = cl0 α + cl0 γ := by
  have hα : HasFiniteLength α := GlobalTheory.ProdLength.hasFiniteLength_of_injective i hi h
  have hγ : HasFiniteLength γ := GlobalTheory.JacquetBlocks.hasFiniteLength_of_surjective q hq h
  rw [class_eq_finite_length_class β h, class_eq_finite_length_class α hα, class_eq_finite_length_class γ hγ, clsGL, clsGL, clsGL, cls_exact i q hi hq he h hα hγ,
    Finsupp.mapDomain_add]
end PositivityTheory.Groth

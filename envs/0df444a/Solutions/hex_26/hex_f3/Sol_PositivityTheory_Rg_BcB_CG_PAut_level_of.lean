-- Prove2me | solution 1 for PositivityTheory.Rg.BcB.CG.PAut.level_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-07T21:48:37.467362+00:00
-- url     : https://prove2.me/submissions/065c6b8c-710f-4799-a177-bd418fe90870

import Definitions.hex_9f.hex_e3.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_HeckeFubiniCompatibility_CompatFub
import Definitions.hex_08.hex_34.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_InfinitesimalCharacterGL_BridgeSt
import Definitions.hex_65.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CenterActsByScalarOnEigenformsStatement
import Definitions.hex_d3.hex_c1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CompactConjugateRationalEntriesBounded
import Definitions.hex_71.hex_26.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_HeckeFubiniCompatibility_PFinInvMulInfGL
import Theorems.hex_eb.hex_1e.Thm_GlobalTheory_LeviIso_IsFrame_ext


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix MeasureTheory
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC PositivityTheory.Rg.BcB.E PositivityTheory.RgBcC
open PositivityTheory.RgTw (Mat G)
open PositivityTheory.Rg.BcB.SpectralAccumulation (Hf finH TypeH)
open PositivityTheory.RgBcC.Bridge (along BridgeSt)
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.CG PositivityTheory.Rg.BcB.CG.PAut
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a : ℕ}
namespace PositivityTheory.Rg.BcB.CG.PAut
theorem _root_.solution (φ : Sm E a) (K : Subgroup (GL (Fin a) (Af E))) (hK : IsOpen (K : Set (GL (Fin a) (Af E))))
    (h : ∀ u ∈ K, ∀ z, φ.1 (z * finGL E a u) = φ.1 z) : IsOpen {k | finRep E a k φ = φ} := by
  have hu : ∀ u ∈ K, finRep E a u φ = φ := fun u hu => Subtype.ext (funext fun z => h u hu z)
  rw [isOpen_iff_forall_mem_open]
  intro k hk
  have hk' : finRep E a k φ = φ := hk
  refine ⟨(fun u => k * u) '' (K : Set (GL (Fin a) (Af E))), ?_, isOpenMap_mul_left k _ hK, ⟨1, K.one_mem, mul_one k⟩⟩
  rintro _ ⟨u, hu', rfl⟩
  change finRep E a (k * u) φ = φ
  rw [map_mul, Module.End.mul_apply, hu u hu', hk']
end PositivityTheory.Rg.BcB.CG.PAut

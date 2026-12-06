-- Prove2me | Definitions.hex_08.hex_34.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_InfinitesimalCharacterGL_BridgeSt
-- name    : Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_InfinitesimalCharacterGL_BridgeSt
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-05T20:54:35.982602+00:00
-- url     : https://prove2.me/theorems/083429de-3ec0-578e-9281-30b51a89a9d6
-- title:
--   Bridge St
-- statement:
--   Definitions and structural lemmas for Bridge St, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/ArchimedeanGelfandKernels/InfinitesimalCharacterGL/BridgeSt.lean

import Definitions.hex_28.hex_c9.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_InfinitesimalCharacterGL_EopW
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField GlobalTheory.CuspRep GlobalTheory.UnitaryBC
namespace PositivityTheory.RgBcC.Bridge
def BridgeSt : Prop :=
  ∀ (E : Type) [Field E] [NumberField E] [IsTotallyComplex E] (a : ℕ) (V : Submodule ℂ (Sm E a))
    (w : InfinitePlace E) (χ : Inf a),
    (∀ φ ∈ V, ∀ g : GA E a, IsEig χ (along w g φ.1)) ↔
      HasInfCharGL V w.embedding (Multiset.map (χ true) Finset.univ.val) ∧
        HasInfCharGL V (ComplexEmbedding.conjugate w.embedding) (Multiset.map (χ false) Finset.univ.val)
end PositivityTheory.RgBcC.Bridge



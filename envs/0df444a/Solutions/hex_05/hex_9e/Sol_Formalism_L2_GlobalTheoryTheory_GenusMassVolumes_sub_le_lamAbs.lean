-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.GenusMassVolumes.sub_le_lamAbs
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T18:26:23.507984+00:00
-- url     : https://prove2.me/submissions/2b90041c-ab7c-4821-85bd-5ee75643c9a9

import Definitions.hex_aa.hex_68.Def_Formalism_LocalToGlobal_GlobalTheory_GL5_VolumeAndDsigCompatOfCompatibleData
import Definitions.hex_d9.hex_25.Def_Formalism_SharpRestriction_GlobalSchurBounds_ThickPlacesCorollaryOfAnyTranslate
import Definitions.hex_cf.hex_50.Def_Formalism_LocalToGlobal_GlobalTheory_GL5_TheoremThreeAllUnitary
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
noncomputable section
namespace Formalism.L2.GlobalTheoryTheory.GenusMassVolumes
open Formalism.BasicNotions Formalism.MainNotions.StandardLattice Finset
private theorem sub_le_lamAbs' {N : ℕ} (lam : Fin N → ℝ) (a b : Fin N) :
    lam a - lam b ≤ lamAbs lam := by
  unfold lamAbs
  calc lam a - lam b ≤ |lam a - lam b| := le_abs_self _
    _ ≤ ⨆ b' : Fin N, |lam a - lam b'| :=
        le_ciSup (f := fun b' : Fin N => |lam a - lam b'|) (Set.finite_range _).bddAbove b
    _ ≤ ⨆ a' : Fin N, ⨆ b' : Fin N, |lam a' - lam b'| :=
        le_ciSup (f := fun a' : Fin N => ⨆ b' : Fin N, |lam a' - lam b'|) (Set.finite_range _).bddAbove a
end Formalism.L2.GlobalTheoryTheory.GenusMassVolumes
end
end

set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.GenusMassVolumes
open Formalism.BasicNotions Formalism.MainNotions.StandardLattice Finset
namespace Formalism.L2.GlobalTheoryTheory.GenusMassVolumes
theorem _root_.solution {N : ℕ} (lam : Fin N → ℝ) (a b : Fin N) : lam a - lam b ≤ lamAbs lam := by
  exact sub_le_lamAbs' lam a b
end Formalism.L2.GlobalTheoryTheory.GenusMassVolumes

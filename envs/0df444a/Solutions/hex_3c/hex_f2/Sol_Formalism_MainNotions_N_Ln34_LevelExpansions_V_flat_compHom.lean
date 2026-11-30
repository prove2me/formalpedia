-- Prove2me | solution 1 for Formalism.MainNotions.N.Ln34.LevelExpansions.V.flat_compHom
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T21:31:31.804599+00:00
-- url     : https://prove2.me/submissions/7886b974-a465-42d3-84e6-6b7468a7f7bf

import Definitions.hex_9a.hex_c2.Def_Formalism_SharpRestriction_LevelLetterCocycles_DownSlotProposition
import Definitions.hex_c1.hex_d8.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_FramePfLoc
import Definitions.hex_99.hex_34.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_FramePfPt
import Definitions.hex_b2.hex_c0.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_LevelValueSmul
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.Ln34 Formalism.MainNotions.N.Ln34.LevelExpansions Formalism.MainNotions.N.Ln34.LevelExpansions.V
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc TensorProduct
namespace Formalism.MainNotions.N.Ln34.LevelExpansions.V
theorem _root_.solution {O LL X : Type*} [CommRing O] [IsDedekindDomain O] [Field LL]
    [Algebra O LL] (hinj : Function.Injective (algebraMap O LL)) [AddCommGroup X] [Module LL X] :
    letI : Module O X := Module.compHom X (algebraMap O LL)
    Module.Flat O X := by
  letI : Module O X := Module.compHom X (algebraMap O LL)
  rw [IsDedekindDomain.flat_iff_torsion_eq_bot]
  refine (Submodule.eq_bot_iff _).mpr fun x hx => ?_
  obtain ⟨⟨o, ho⟩, hox⟩ := (Submodule.mem_torsion_iff x).mp hx
  have h1 : algebraMap O LL o • x = 0 := hox
  have h2 : algebraMap O LL o ≠ 0 := (map_ne_zero_iff _ hinj).mpr (nonZeroDivisors.ne_zero ho)
  exact (smul_eq_zero.mp h1).resolve_left h2
end Formalism.MainNotions.N.Ln34.LevelExpansions.V

-- Prove2me | Definitions.hex_ed.hex_ba.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_GEqTie
-- name    : Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_GEqTie
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-03T19:13:50.316604+00:00
-- url     : https://prove2.me/theorems/edbaab3d-8bf0-597d-a5b6-2d7a58894c6b
-- title:
--   GEq Tie
-- statement:
--   Definitions and structural lemmas for GEq Tie, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/LevelTypeEquivalence/GEqTie.lean

import Definitions.hex_e5.hex_27.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_ThFEquivOf
import Definitions.hex_e6.hex_ff.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_MemBlockTriangularTwoBlockSizesOfLe
import Definitions.hex_89.hex_74.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_ContinuousSplitInv
import Theorems.hex_83.hex_1e.Thm_Formalism_IndefR_Lev_finE_eq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.DivisionValues Polynomial
open scoped TensorProduct InnerProductSpace
namespace Formalism.IndefR.Eqv.Act
open Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Links.RealDat
attribute [local instance] Formalism.BasicNotions.Host.cmStar
section Lift
variable {D : D7} (V : HSp D)
end Lift
section Ad
variable {G Γ W : Type} [Group G] [Group Γ] [NormedAddCommGroup W] [InnerProductSpace ℂ W] (ι : Γ →* G)
end Ad
section Coef
variable {D : D7} {V : HSp D} (c : CoefA V)
end Coef
variable {D : D7} {G : Type} [Group G] [Fintype G] {Pl0 T : Type} {A : FamIn D.what₂.LL G Pl0 T D.R.m}
variable {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL] (R : RealDat D A Ks)
theorem mem_Q_of_lift (t : T) (g : G) {κ0 : GA D D.sp.X'} (hκ0 : IsLevelLift D.sp.X' R.βX (R.datXt t) (R.eG g) κ0) :
    (finHom D.sp.X').rangeRestrict κ0 ∈ (levEnv D.sp.X' R.βX (R.datXt t)).Q := by
  show Formalism.UG.bc (swapAE D) (finHom D.sp.X' κ0) ∈ lev D.sp.cm D.sp.X'.gram R.βX (flagL (R.datXt t))
  rw [← finE_eq]
  exact ⟨hκ0.2.1, Subgroup.mem_top _⟩
end Formalism.IndefR.Eqv.Act
end



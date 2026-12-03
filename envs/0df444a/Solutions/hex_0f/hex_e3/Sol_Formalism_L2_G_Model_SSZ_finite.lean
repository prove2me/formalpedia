-- Prove2me | solution 1 for Formalism.L2.G.Model.SSZ_finite
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T05:12:13.08947+00:00
-- url     : https://prove2.me/submissions/90365be3-d79a-40a3-9815-4ee5779b3d09

import Definitions.hex_b4.hex_73.Def_Formalism_GradedWeylDivisibility_FinalD
import Definitions.hex_93.hex_5e.Def_Formalism_ThetaLogCoordinates_ResidueClassEstimates_FinalT
import Definitions.hex_1b.hex_2d.Def_Formalism_SharpRestriction_GrowthBounds_TableLineDegreeFive
import Definitions.hex_da.hex_0a.Def_Formalism_SharpRestriction_GrowthBounds_ProjectionLemmaBaseLevel
import Definitions.hex_85.hex_1a.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSystems
import Definitions.hex_6a.hex_d8.Def_Formalism_PeriodIntegrals_AdmissibleModel_WeylDim

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset
noncomputable section
open Formalism Formalism.L2 Formalism.L2.G Formalism.L2.G.Model
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility Formalism.InvariantFactorPaths.GelfandTsetlinBases
namespace Formalism.L2.G.Model
theorem _root_.solution (k : ℕ) (κ : Fin k → ℤ) : Finite (SSZ k κ) := by
  have hb : ∀ g : SSZ k κ, ∀ a t, g.1 a t < (∑ t, (κ t).toNat) + 1 := by
    intro g a t
    have h1 : g.1 a t ≤ ∑ a', g.1 a' t :=
      Finset.single_le_sum (f := fun a' => g.1 a' t) (fun _ _ => Nat.zero_le _) (Finset.mem_univ a)
    have e := g.2.2 t
    have hnn : 0 ≤ κ t := by rw [← e]; positivity
    have e2 : (((κ t).toNat : ℕ) : ℤ) = κ t := Int.toNat_of_nonneg hnn
    have h2 : (∑ a', g.1 a' t) = (κ t).toNat := by exact_mod_cast e.trans e2.symm
    have h3 : (κ t).toNat ≤ ∑ t', (κ t').toNat :=
      Finset.single_le_sum (f := fun t' => (κ t').toNat) (fun _ _ => Nat.zero_le _) (Finset.mem_univ t)
    omega
  exact Finite.of_injective
    (fun g : SSZ k κ => fun a t => (⟨g.1 a t, hb g a t⟩ : Fin ((∑ t, (κ t).toNat) + 1)))
    (fun g h e => Subtype.ext (funext fun a => funext fun t =>
      congrArg Fin.val (congrFun (congrFun e a) t)))
end Formalism.L2.G.Model

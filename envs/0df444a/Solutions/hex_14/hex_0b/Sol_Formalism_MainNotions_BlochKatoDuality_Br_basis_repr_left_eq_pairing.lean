-- Prove2me | solution 1 for Formalism.MainNotions.BlochKatoDuality.Br.basis_repr_left_eq_pairing
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T19:34:01.106058+00:00
-- url     : https://prove2.me/submissions/cf2141bf-ebd5-4832-9c88-7ad1e6b6d2e2

import Definitions.hex_eb.hex_bc.Def_Formalism_SharpRestriction_LevelLetterCocycles_BlochKatoDuality
import Definitions.hex_3d.hex_ce.Def_Formalism_WachLatticeTwists_LatticeDualFibres_PropLocContOfLattices
import Definitions.hex_49.hex_2d.Def_Formalism_WeaklyAdmissibleFiltrations_PhtGalois
import Definitions.hex_e3.hex_bb.Def_Formalism_SharpRestriction_LevelLetterCocycles_RamificationTwoAndConjugationAtQAndD

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions.N Module
open Formalism.NG (KO annih)
open Formalism Formalism.MainNotions Formalism.MainNotions.BlochKatoDuality
open Formalism.MainNotions.BlochKatoDuality.Br
variable {O LL : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field LL]
    [Algebra O LL] [IsFractionRing O LL]
variable {V V' W W' : Type} [AddCommGroup V] [Module LL V] [Module O V] [IsScalarTower O LL V]
    [AddCommGroup V'] [Module LL V'] [Module O V'] [IsScalarTower O LL V']
    [AddCommGroup W] [Module LL W] [Module O W] [IsScalarTower O LL W]
    [AddCommGroup W'] [Module LL W'] [Module O W'] [IsScalarTower O LL W']
namespace Formalism.MainNotions.BlochKatoDuality.Br
theorem _root_.solution {ι : Type} [Fintype ι] [DecidableEq ι] (P : V →ₗ[LL] V' →ₗ[LL] LL)
    (b : Basis ι LL V) (b' : Basis ι LL V') (hδ : ∀ i j, P (b i) (b' j) = if i = j then 1 else 0)
    (x : V) (i : ι) : b.repr x i = P x (b' i) := by
  have h : P x (b' i) = ∑ j, b.repr x j * P (b j) (b' i) := by
    conv_lhs => rw [← b.sum_repr x]
    rw [map_sum, LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul, LinearMap.smul_apply, smul_eq_mul]
  rw [h, Finset.sum_eq_single i]
  · rw [hδ, if_pos rfl, mul_one]
  · intro j _ hj
    rw [hδ, if_neg hj, mul_zero]
  · intro hi
    exact absurd (Finset.mem_univ i) hi
end Formalism.MainNotions.BlochKatoDuality.Br

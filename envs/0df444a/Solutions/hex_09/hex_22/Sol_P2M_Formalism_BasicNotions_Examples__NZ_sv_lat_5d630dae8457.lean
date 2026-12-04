-- Prove2me | solution 1 for P2M_Formalism_BasicNotions_Examples__NZ_sv_lat_5d630dae8457
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T05:39:28.870539+00:00
-- url     : https://prove2.me/submissions/1e5fb4ae-ff19-4cc8-9e56-e69990b874b3

import Definitions.hex_9a.hex_36.Def_Formalism_LocalRingCardinality_SpanPowerMembership_EmbeddingBaseFieldCondition
import Definitions.hex_55.hex_9d.Def_Formalism_LocalRingCardinality_SpanPowerMembership_EMjNApply
import Theorems.hex_33.hex_d9.Thm_P2M_Formalism_BasicNotions_Examples__TwCore_range_incl_eq_span_5e22c86bb6e1


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Examples₂ Formalism.BasicNotions.Examples₂.NZ
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.MainNotions.Inhab
open scoped TensorProduct
variable (D : D7) [hL : IsEmpty D.nd.Loc] (C : TwCore D.R D.host D.what₂ D.LL0 D.nd) (I : NzIn C)
  (he : ∀ g : G0g D.nd, D.what₂.embLL ((I.eL g : ↥D.LL0) : D.what₂.LL) = D.ntypes.e0.coeff g)
  (E : EmbC D C)
variable (M : HLat D.what₂.LL) (w : D.what₂.places.Pl) (j : ℕ) (eI : I.ix j → M.ι)
variable (hb : Function.Bijective eI)
namespace Formalism.BasicNotions.Examples₂.NZ
theorem _root_.solution : NForms.IsLatIn (Submodule.span (C.Ok (E.twI w) 1) (Set.range (sv D C I E w j))) ⊤ := by
  refine ⟨Submodule.fg_span (Set.finite_range _), le_top, fun x _ => ?_⟩
  obtain ⟨z, rfl⟩ := (vE D C I E w j).surjective x
  obtain ⟨c, hc⟩ := IsLocalization.exist_integer_multiples (nonZeroDivisors (C.Ok (E.twI w) 1)) Finset.univ z
  refine ⟨c, nonZeroDivisors.ne_zero c.2, ?_⟩
  have h1 : (c : C.Ok (E.twI w) 1) • z ∈
      LinearMap.range (TwCore.incl (C.Ok (E.twI w) 1) (FractionRing (C.Ok (E.twI w) 1)) (I.ix j)) :=
    (TwCore.mem_range_incl _).mpr fun y => hc y (Finset.mem_univ y)
  rw [TwCore.range_incl_eq_span] at h1
  rw [← map_smul]
  have h2 := Submodule.mem_map_of_mem (f := (vE D C I E w j).toLinearMap) h1
  rw [Submodule.map_span, ← Set.range_comp] at h2
  exact h2
end Formalism.BasicNotions.Examples₂.NZ

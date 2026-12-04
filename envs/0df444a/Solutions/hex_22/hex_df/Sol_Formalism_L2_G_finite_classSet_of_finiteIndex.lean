-- Prove2me | solution 1 for Formalism.L2.G.finite_classSet_of_finiteIndex
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T19:48:00.408085+00:00
-- url     : https://prove2.me/submissions/6763c4be-4a5c-40ff-9cc6-87e1add55c35

import Definitions.hex_fa.hex_ed.Def_Formalism_LocalToGlobal_GroupLattices_LevelCharts_LevelWithoutExtraPlaces
import Definitions.hex_3f.hex_f5.Def_Formalism_SatakeDualWeyl_KpqSubgroupCompact
import Definitions.hex_0c.hex_c8.Def_Formalism_LocalToGlobal_GroupLattices_LevelCharts_FiniteClassSetOfFiniteIndex
import Theorems.hex_7f.hex_fe.Thm_Formalism_UG_Final_KpqSubgroupCompact


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions NumberField IsDedekindDomain Matrix Formalism.UG
open scoped TensorProduct
open Formalism Formalism.L2 Formalism.L2.G
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E]
namespace Formalism.L2.G
theorem _root_.solution {G : Type} [Group G] (Γ K K' : Subgroup G) (_h : K' ≤ K) [Finite (ClassSet Γ K)]
    [Finite (K ⧸ K'.subgroupOf K)] : Finite (ClassSet Γ K') := by
  classical
  let f : ClassSet Γ K × (K ⧸ K'.subgroupOf K) → ClassSet Γ K' :=
    fun p => DoubleCoset.mk Γ K' (Quotient.out p.1 * ((Quotient.out p.2 : K) : G))
  refine Finite.of_surjective f ?_
  intro q
  obtain ⟨g, rfl⟩ := Quotient.mk''_surjective q
  obtain ⟨γ, k, hγ, hk, hout⟩ := DoubleCoset.mk_out_eq_mul Γ K g
  let kinv : K := ⟨k⁻¹, K.inv_mem hk⟩
  obtain ⟨h, hh⟩ := QuotientGroup.mk_out_eq_mul (K'.subgroupOf K) kinv
  refine ⟨(DoubleCoset.mk Γ K g, (QuotientGroup.mk kinv : K ⧸ K'.subgroupOf K)), ?_⟩
  have e1 : (Quotient.out (DoubleCoset.mk Γ K g) : G) = γ * g * k := hout
  have e2 : ((Quotient.out (QuotientGroup.mk kinv : K ⧸ K'.subgroupOf K) : K) : G) = k⁻¹ * ((h : K) : G) :=
    (congrArg (fun x : K => (x : G)) hh).trans rfl
  show DoubleCoset.mk Γ K' (Quotient.out (DoubleCoset.mk Γ K g) *
      ((Quotient.out (QuotientGroup.mk kinv : K ⧸ K'.subgroupOf K) : K) : G)) = DoubleCoset.mk Γ K' g
  rw [e1, e2, DoubleCoset.eq]
  refine ⟨γ⁻¹, Γ.inv_mem hγ, ((h : K) : G)⁻¹, K'.inv_mem (Subgroup.mem_subgroupOf.mp h.2), ?_⟩
  group
end Formalism.L2.G

-- Prove2me | solution 1 for LateralTheory.E.LeafTwTensExistsPf.tau_isTensor
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T21:15:37.437361+00:00
-- url     : https://prove2.me/submissions/68090a1b-bbe4-4f1f-907e-9e0f6d3ffda4

import Definitions.hex_61.hex_f6.Def_Development_EtaleCohomology_EtaleSheaves_LeafTwPairHtpyPf
import Definitions.hex_0c.hex_49.Def_Development_EtaleCohomology_EtaleSheaves_LeafTwTensExistsPf
import Theorems.hex_cc.hex_8f.Thm_LateralTheory_E_LeafTwTensExistsPf_lift_eq
import Theorems.hex_26.hex_a4.Thm_LateralTheory_E_LeafTwTensExistsPf_Phi_nat
import Theorems.hex_40.hex_7b.Thm_LateralTheory_E_LeafTwTensExistsPf_Phi_bij

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC MonoidalCategory
open scoped TensorProduct DirectSum
open LateralTheory LateralTheory.E LateralTheory.E.LeafTwTensExistsPf
variable {R : Type} [CommRing R]
namespace LateralTheory.E.LeafTwTensExistsPf
theorem _root_.solution (I J : Cx R) : (tau I J).IsTensor := by
  constructor
  · intro U w y
    refine ⟨_, Presheaf.imageSieve_mem Scheme.etaleTopology (toSheafify Scheme.etaleTopology ((P I J).X w)) y, ?_⟩
    rintro V g ⟨t, ht⟩
    obtain ⟨x, rfl⟩ := (Phi_bij I J V w).2 t
    exact ⟨x, by rw [lift_eq]; exact ht⟩
  · intro U w x hx
    rw [lift_eq] at hx
    have hm := Presheaf.equalizerSieve_mem Scheme.etaleTopology (toSheafify Scheme.etaleTopology ((P I J).X w))
      (X := op U) (Phi I J U w x) 0 (by rw [map_zero]; exact hx)
    refine ⟨_, hm, ?_⟩
    intro V g hg
    apply (Phi_bij I J V w).1
    rw [map_zero, ← Phi_nat]
    have hg' : ((P I J).X w |>.map g.op).hom (Phi I J U w x) = ((P I J).X w |>.map g.op).hom 0 := hg
    rw [hg', map_zero]
end LateralTheory.E.LeafTwTensExistsPf

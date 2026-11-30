-- Prove2me | solution 1 for PeterfalviProblem.commute_two_zero_of_mem
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T07:49:34.476324+00:00
-- url     : https://prove2.me/submissions/70db5ccc-8f74-4c6f-b104-011ed2acbc45

import Definitions.hex_1f.hex_95.Def_PeterfalviProblem_Algebra_InverseClosedSubgroup
import Definitions.hex_11.hex_00.Def_PeterfalviProblem_Proof_FieldLayers
import Definitions.hex_a8.hex_fa.Def_PeterfalviProblem_Proof_CommutingSubgroup
import Theorems.hex_18.hex_71.Thm_PeterfalviProblem_conj_layerFieldHom_zero
import Theorems.hex_5d.hex_e2.Thm_PeterfalviProblem_conj_layerFieldHom_one
section
namespace PeterfalviProblem
section FixedPoint
variable {p q : ℕ} [Fact p.Prime] {G : Type*} [Group G]
private theorem commute_conj {H : Type*} [Group H] {a b : H} (h : Commute a b) (c : H) :
    Commute (c⁻¹ * a * c) (c⁻¹ * b * c) := by
  have e1 : (c⁻¹ * a * c) * (c⁻¹ * b * c) = c⁻¹ * (a * b) * c := by group
  have e2 : (c⁻¹ * b * c) * (c⁻¹ * a * c) = c⁻¹ * (b * a) * c := by group
  unfold Commute SemiconjBy
  rw [e1, e2, h.eq]
end FixedPoint
end PeterfalviProblem
end

set_option autoImplicit false
open PeterfalviProblem
variable {p q : ℕ} [Fact p.Prime] {G : Type*} [Group G]
namespace PeterfalviProblem
theorem _root_.solution (data : Witness p q G) (hp : p = 3) {e : ℕ}
    {s : GaloisField p q} (hs : s ∈ commSubgroup data e) (t : GaloisField p q) :
    Commute (layerFieldHom data 2 (Multiplicative.ofAdd t))
      (layerFieldHom data 0 (Multiplicative.ofAdd (s * t ^ e))) := by
  have hmap := commute_conj (hs t) (conjGen data ^ 2)
  rwa [conj_layerFieldHom_zero data, conj_layerFieldHom_one data hp] at hmap
end PeterfalviProblem

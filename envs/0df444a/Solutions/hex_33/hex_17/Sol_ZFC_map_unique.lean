-- Prove2me | solution 1 for ZFC.map_unique
-- status  : ACCEPTED   (prove)
-- author  : @Gonçalo Perdigão
-- created : 2026-11-29T13:47:34.832235+00:00
-- url     : https://prove2.me/submissions/72e06917-ccae-4502-9a58-6f4c401614a3

import Definitions.hex_4e.hex_f0.Def_ZFC_image_map
import Theorems.hex_06.hex_33.Thm_ZFC_pair_injective


universe u
namespace ZFC

theorem _root_.solution {f : ZFC.{u} → ZFC.{u}} [Definable₁ f] {x z : ZFC.{u}} (zx : z ∈ x) : ∃! w, pair z w ∈ map f x := by
  refine ⟨f z, ZFC.image.mk _ _ zx, ?_⟩
  intro y hy
  obtain ⟨w, _, hw⟩ := ZFC.mem_image.mp hy
  obtain ⟨rfl, hh⟩ := ZFC.pair_injective hw
  exact hh.symm


end ZFC

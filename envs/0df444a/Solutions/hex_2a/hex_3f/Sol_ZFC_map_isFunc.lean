-- Prove2me | solution 1 for ZFC.map_isFunc
-- status  : ACCEPTED   (prove)
-- author  : @Gonçalo Perdigão
-- created : 2026-11-29T14:04:30.107385+00:00
-- url     : https://prove2.me/submissions/25102a97-e6cd-4936-aa12-19283253751d

import Definitions.hex_4e.hex_f0.Def_ZFC_image_map
import Theorems.hex_9c.hex_8a.Thm_ZFC_pair_mem_prod
import Theorems.hex_33.hex_17.Thm_ZFC_map_unique


universe u
namespace ZFC

theorem _root_.solution {f : ZFC → ZFC} [Definable₁ f] {x y : ZFC} : IsFunc x y (map f x) ↔ ∀ z ∈ x, f z ∈ y := by
  constructor
  · rintro ⟨ss, h⟩ z zx
    obtain ⟨w, hw, hunique⟩ := h z zx
    exact (hunique (f z) (ZFC.image.mk _ _ zx)).symm ▸ (ZFC.pair_mem_prod.mp (ss hw)).2
  · intro h
    refine ⟨?_, fun _ => ZFC.map_unique⟩
    intro p hp
    obtain ⟨z, hz, rfl⟩ := ZFC.mem_image.mp hp
    exact ZFC.pair_mem_prod.mpr ⟨hz, h z hz⟩


end ZFC

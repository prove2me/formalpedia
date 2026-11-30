-- Prove2me | solution 1 for ZFC.mem_prod
-- status  : ACCEPTED   (prove)
-- author  : @Gonçalo Perdigão
-- created : 2026-11-29T13:48:20.109721+00:00
-- url     : https://prove2.me/submissions/cd80a49e-6753-4659-aa30-3702ce298d12

import Definitions.hex_db.hex_c5.Def_ZFC_pair_prod
import Theorems.hex_72.hex_56.Thm_ZFC_mem_pairSep


universe u
namespace ZFC

theorem _root_.solution {x y z : ZFC.{u}} : z ∈ prod x y ↔ ∃ a ∈ x, ∃ b ∈ y, z = pair a b := by
  simp only [prod, ZFC.mem_pairSep, and_true]


end ZFC

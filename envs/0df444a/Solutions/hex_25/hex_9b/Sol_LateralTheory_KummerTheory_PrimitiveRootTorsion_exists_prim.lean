-- Prove2me | solution 1 for LateralTheory.KummerTheory.PrimitiveRootTorsion.exists_prim
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T19:41:44.182252+00:00
-- url     : https://prove2.me/submissions/76802d60-116f-4e01-9285-aa95831e5910

import Definitions.hex_b5.hex_78.Def_Development_EtaleCohomology_KummerTheory_TwSecPf
import Definitions.hex_4b.hex_e7.Def_Development_EtaleCohomology_KummerTheory_PrimTorsPf
import Theorems.hex_5f.hex_c8.Thm_LateralTheory_KummerTheory_PrimitiveRootTorsion_aeval_cyc
import Theorems.hex_de.hex_1f.Thm_LateralTheory_KummerTheory_PrimitiveRootTorsion_neZero_res

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Polynomial IsLocalRing GlobalTheory.EtC
open LateralTheory LateralTheory.KummerTheory LateralTheory.KummerTheory.PrimitiveRootTorsion
namespace LateralTheory.KummerTheory.PrimitiveRootTorsion
theorem _root_.solution {q : ℕ} [NeZero q] {B : Type} [CommRing B] [HenselianLocalRing B]
    [IsSepClosed (ResidueField B)] (hq : IsUnit (q : B)) : Nonempty (Prim q B) := by
  have := neZero_res hq
  obtain ⟨μ, hμ⟩ := IsSepClosed.exists_root (cyclotomic q (ResidueField B))
    (degree_cyclotomic_pos q _ (Nat.pos_of_ne_zero (NeZero.ne q))).ne' (separable_cyclotomic q _)
  obtain ⟨a0, rfl⟩ := residue_surjective μ
  have hev : residue B (eval a0 (cyclotomic q B)) = eval (residue B a0) (cyclotomic q (ResidueField B)) := by
    rw [← Polynomial.eval₂_hom, ← Polynomial.eval_map, map_cyclotomic]
  have hder : residue B (eval a0 (derivative (cyclotomic q B))) =
      eval (residue B a0) (derivative (cyclotomic q (ResidueField B))) := by
    rw [← Polynomial.eval₂_hom, ← Polynomial.eval_map, ← Polynomial.derivative_map, map_cyclotomic]
  obtain ⟨a, ha, -⟩ := HenselianLocalRing.is_henselian (cyclotomic q B) (cyclotomic.monic q B) a0
    (by rw [← residue_eq_zero_iff, hev]; exact hμ)
    (by
      apply isUnit_of_map_unit (residue B)
      rw [hder, isUnit_iff_ne_zero]
      have h := (separable_cyclotomic q (ResidueField B)).aeval_derivative_ne_zero
        (x := residue B a0) (by rw [Polynomial.coe_aeval_eq_eval]; exact hμ)
      rwa [Polynomial.coe_aeval_eq_eval] at h)
  exact ⟨⟨a, hq, by rw [aeval_cyc]; exact ha⟩⟩
end LateralTheory.KummerTheory.PrimitiveRootTorsion

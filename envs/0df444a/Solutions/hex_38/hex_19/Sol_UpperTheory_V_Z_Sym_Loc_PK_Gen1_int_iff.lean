-- Prove2me | solution 1 for UpperTheory.V.Z.Sym.Loc.PK.Gen1.int_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T18:29:27.081131+00:00
-- url     : https://prove2.me/submissions/c1d515d5-ac9a-49a4-85be-7370180fa5d7

import Definitions.hex_c7.hex_8d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_LocalHermitianForms_CintIdx
import Definitions.hex_d2.hex_10.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_LocalHermitianForms_IrreducibleParity_MemCOfInt
import Definitions.hex_ab.hex_99.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_LocalHermitianForms_LocalOrbitCounts_LatCls
import Definitions.hex_c8.hex_fc.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_LocalHermitianForms_FixedPointCriteria_IntDown
import Theorems.hex_99.hex_05.Thm_UpperTheory_V_Z_Sym_Loc_PK_sq_int
import Theorems.hex_86.hex_cc.Thm_UpperTheory_V_Z_Sym_Loc_PK_int_down
import Theorems.hex_e6.hex_8b.Thm_UpperTheory_V_Z_Sym_Loc_PK_Gen1_int
import Theorems.hex_11.hex_9a.Thm_UpperTheory_V_Z_Sym_Loc_PK_Gen1_im_ne
import Theorems.hex_01.hex_b5.Thm_UpperTheory_V_Z_Sym_Loc_algebraMap_etau
import Theorems.hex_83.hex_77.Thm_UpperTheory_V_Z_Sym_Loc_isIntegral_star


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open UpperTheory UpperTheory.V UpperTheory.V.Z UpperTheory.V.Z.Sym UpperTheory.V.Z.Sym.Loc UpperTheory.V.Z.Sym.Loc.PK
open QuadraticAlgebra Matrix UpperTheory.V.Z.Sym UpperTheory.V.Z.Sym.Loc
variable {O K : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field K] [Algebra O K] {Δ τ : K}
namespace UpperTheory.V.Z.Sym.Loc.PK
namespace Gen1
theorem _root_.solution (L : IsLoc O Δ) {x : Etau K τ} (h : Gen1 O x) (y : Etau K τ) :
    IsIntegral O y ↔ ∃ a b : O, y = algebraMap O _ a + algebraMap O _ b * x := by
  refine ⟨fun hy => ?_, ?_⟩
  · have h0 := h.im_ne
    obtain ⟨u, hu⟩ := h.disc
    obtain ⟨d, hd⟩ := int_down L (y.im ^ 2 * (τ ^ 2 - 4)) (by
      convert (hy.sub (isIntegral_star hy)).pow 2 using 1
      ext <;> simp [sq] <;> ring)
    have hi : algebraMap O K u * algebraMap O K (u⁻¹ : Oˣ) = 1 := by rw [← map_mul, Units.mul_inv, map_one]
    obtain ⟨b, hb⟩ := sq_int L (y.im / x.im) (d * (u⁻¹ : Oˣ)) (by
      rw [map_mul, hd]; rw [hu] at hi; field_simp; linear_combination (-y.im ^ 2) * hi)
    obtain ⟨a, ha⟩ := int_down (τ := τ) L (y.re - y.im / x.im * x.re) (by
      convert hy.sub ((isIntegral_algebraMap (x := b)).mul h.int) using 1
      rw [algebraMap_etau (O := O), hb]
      ext <;> simp
      field_simp; ring)
    refine ⟨a, b, ?_⟩
    rw [algebraMap_etau a, algebraMap_etau b, ha, hb]
    ext <;> simp
    field_simp
  · rintro ⟨a, b, rfl⟩
    exact isIntegral_algebraMap.add (isIntegral_algebraMap.mul h.int)
end Gen1
end UpperTheory.V.Z.Sym.Loc.PK

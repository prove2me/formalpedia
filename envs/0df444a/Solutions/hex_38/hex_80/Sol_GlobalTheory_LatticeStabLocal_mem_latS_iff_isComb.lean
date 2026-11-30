-- Prove2me | solution 1 for GlobalTheory.LatticeStabLocal.mem_latS_iff_isComb
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T14:35:23.13218+00:00
-- url     : https://prove2.me/submissions/5754e987-a7d1-4934-bbbc-ad3737f87e49

import Mathlib
import Definitions.hex_62.hex_ff.Def_Formalism_LocalRingCardinality_DataLevel
import Definitions.hex_5b.hex_8a.Def_Formalism_LocalRingCardinality_DataLevelD
import Definitions.hex_8f.hex_6e.Def_Formalism_SharpRestriction_GlobalSchurBounds_GeneralLinearActions_GapAtLeast
import Definitions.hex_4a.hex_5b.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Afsplit
import Definitions.hex_04.hex_38.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Levelaf
import Definitions.hex_4e.hex_df.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_MemStabGLAdeleIff
import Theorems.hex_a6.hex_95.Thm_GlobalTheory_LatticeStabLocal_isComb_zero
import Theorems.hex_5e.hex_30.Thm_GlobalTheory_LatticeStabLocal_IsComb_add
import Theorems.hex_5e.hex_39.Thm_GlobalTheory_LatticeStabLocal_isComb_tmul
import Theorems.hex_dd.hex_cd.Thm_GlobalTheory_LatticeStabLocal_IsComb_smul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Formalism.UG Formalism.BasicNotions Formalism.MainNotions.StandardLattice
open scoped TensorProduct
open GlobalTheory GlobalTheory.LatticeStabLocal
variable {F E : Type} [Field F] [Field E] [NumberField E] [Algebra F E] {n : Type}
  {R : Type} [CommRing R] [Algebra F R] (T : Subring R) (N : Submodule (𝓞 E) (n → E))
  {k : ℕ} (s : Fin k → N)
variable {T N s}
namespace GlobalTheory.LatticeStabLocal
theorem _root_.solution (hs : Submodule.span ℤ (Set.range s) = ⊤) (u : n → E ⊗[F] R) :
    u ∈ latS R (tensInt (F := F) R (intOE E) T) N ↔ IsComb T N s u := by
  constructor
  · intro hu
    unfold latS at hu
    induction hu using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨w, hw, rfl⟩ := hx
      exact isComb_tmul hs hw (one_mem T)
    | zero => exact isComb_zero
    | add x y _ _ hx hy => exact hx.add hy
    | smul t x _ hx => exact IsComb.smul hs t.2 hx
  · rintro ⟨a, ha, ea⟩
    have e : u = ∑ j, (⟨(1 : E) ⊗ₜ[F] a j, Subring.subset_closure (Or.inr ⟨⟨a j, ha j⟩, rfl⟩)⟩ :
        tensInt (F := F) R (intOE E) T) • fun i => inclE (F := F) R ((s j : n → E) i) := by
      funext i
      rw [ea, Finset.sum_apply]
      refine Finset.sum_congr rfl fun j _ => ?_
      change _ = ((1 : E) ⊗ₜ[F] a j) * ((s j : n → E) i ⊗ₜ[F] (1 : R))
      rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one]
    rw [e]
    exact sum_mem fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨s j, (s j).2, rfl⟩)
end GlobalTheory.LatticeStabLocal

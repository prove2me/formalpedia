-- Prove2me | solution 1 for GlobalTheory.EisRestrictSplit.restrictedLattice_split
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T06:03:12.630804+00:00
-- url     : https://prove2.me/submissions/6a46f81b-1e8d-439d-9787-0d23dcd74d09

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_e6.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EisAtMinusRho
import Definitions.hex_12.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoreConcl
import Definitions.hex_c9.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsTransv
import Definitions.hex_5c.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsLineReps
import Definitions.hex_fd.hex_df.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemLatticeZeroTorus
import Definitions.hex_cb.hex_53.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RestrictedLatticeSplit
import Theorems.hex_3e.hex_d3.Thm_GlobalTheory_EisRestrictSplit_mulVec_eq_hE
import Theorems.hex_22.hex_fd.Thm_GlobalTheory_EisRestrictSplit_witt_frame_tail_mem_orthogonal
import Theorems.hex_ba.hex_16.Thm_GlobalTheory_CuspGeneric_IsMir_succ
import Theorems.hex_4d.hex_05.Thm_GlobalTheory_EisRestrict_hE_J0
import Theorems.hex_08.hex_94.Thm_GlobalTheory_Eis_EisRegularAt_succ
import Theorems.hex_90.hex_0d.Thm_P2M_GlobalTheory_EisRestrict___coordTail_354f7daa8659


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet GlobalTheory.EisRes GlobalTheory.EisRestrict
open GlobalTheory.Doubling (absE)
open GlobalTheory GlobalTheory.EisRestrictSplit
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) {n : ℕ}
  (J : Matrix (Fin n) (Fin n) E)
variable {σ J}
namespace GlobalTheory.EisRestrictSplit
theorem _root_.solution : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (n : ℕ)
    (J : Matrix (Fin n) (Fin n) E) (r : ℕ) (X Y : Matrix (Fin n) (Fin (r + 1)) E),
    IsCMExt F E σ → IsHermND σ J → IsWittFrame σ J X Y →
    ∀ (L : Submodule (𝓞 E) (Fin n → E)) (a : GL (Fin n) (AF F ⊗[F] E)), GlobalTheory.EisLine.IsAdapted σ J X Y L a →
    ∀ z ∈ L0 σ J X Y L, ∀ i, ((Formalism.UG.cT (σ : E →+* E) (Y0 σ J X Y) * J0 σ J X Y) *ᵥ z) i • (X0 σ J X Y)ᵀ i ∈ L0 σ J X Y L ∧
      ((Formalism.UG.cT (σ : E →+* E) (X0 σ J X Y) * J0 σ J X Y) *ᵥ z) i • (Y0 σ J X Y)ᵀ i ∈ L0 σ J X Y L := by
  intro F E _ _ _ _ _ σ n J r X Y hσ hJ hW L a hA z hz i
  obtain ⟨hXi, hYi⟩ := witt_frame_tail_mem_orthogonal hσ hJ hW i
  have hX := ι_coordTail σ J X Y X i hXi
  have hY := ι_coordTail σ J X Y Y i hYi
  have hz' : ι σ J X Y z ∈ L := hz
  have c1 : ((Formalism.UG.cT (σ : E →+* E) (Y0 σ J X Y) * J0 σ J X Y) *ᵥ z) i =
      ((Formalism.UG.cT (σ : E →+* E) Y * J) *ᵥ ι σ J X Y z) i.succ := by
    rw [mulVec_eq_hE, mulVec_eq_hE, hE_J0]
    exact congrArg (hE σ J · _) hY
  have c2 : ((Formalism.UG.cT (σ : E →+* E) (X0 σ J X Y) * J0 σ J X Y) *ᵥ z) i =
      ((Formalism.UG.cT (σ : E →+* E) X * J) *ᵥ ι σ J X Y z) i.succ := by
    rw [mulVec_eq_hE, mulVec_eq_hE, hE_J0]
    exact congrArg (hE σ J · _) hX
  obtain ⟨s1, s2⟩ := hA.split _ hz' i.succ
  refine ⟨?_, ?_⟩
  · show ι σ J X Y _ ∈ L
    rw [map_smul, c1]
    convert s1 using 2
    exact hX
  · show ι σ J X Y _ ∈ L
    rw [map_smul, c2]
    convert s2 using 2
    exact hY
end GlobalTheory.EisRestrictSplit

-- Prove2me | solution 1 for GlobalTheory.UCls.KGrp.isKM_image
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T11:25:59.33071+00:00
-- url     : https://prove2.me/submissions/733794b5-ad2d-4241-b216-38ae8d5774b0

import Mathlib
import Definitions.hex_26.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InstMeasurableSpaceRealSU
import Definitions.hex_4c.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsLatticeRationalVectorsInAdelicTranslate
import Definitions.hex_43.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HatKMConjImp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.UCls GlobalTheory.UCls.KGrp
open NumberField IsDedekindDomain Matrix GlobalTheory.AdLat GlobalTheory.UCls
variable {F E : Type} [Field F] [NumberField F] [Field E] [Algebra F E] {n : ℕ}
namespace GlobalTheory.UCls.KGrp
theorem _root_.solution (c : E ≃ₐ[F] E) (G : Matrix (Fin n) (Fin n) E) (L : Set (Fin n → E)) (M : ℕ)
    {k : Matrix (Fin n) (Fin n) (RA F E)} (hk : IsKM c G L M k) :
    k.mulVec '' (hat F L : Set (Fin n → RA F E)) = (hat F L : Set (Fin n → RA F E)) := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨z, hz, e⟩ := hk.2.1 y hy
    have : k *ᵥ y = y + M • z := by rw [← e]; abel
    show k *ᵥ y ∈ hat F L
    rw [this]; exact add_mem hy (nsmul_mem hz M)
  · intro hx
    obtain ⟨y, hy, e⟩ := hk.2.2 x hx
    exact ⟨y, hy, e⟩
end GlobalTheory.UCls.KGrp

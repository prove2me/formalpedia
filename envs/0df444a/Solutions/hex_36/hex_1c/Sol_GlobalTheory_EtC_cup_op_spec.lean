-- Prove2me | solution 1 for GlobalTheory.EtC.cup_op_spec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T20:15:02.07517+00:00
-- url     : https://prove2.me/submissions/292ada98-0c70-496c-b1eb-1c6083cf66f6

import Mathlib
import Definitions.hex_36.hex_2c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PullHlComp
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_d8.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsZeroChains
import Definitions.hex_40.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FaceSubMid
import Definitions.hex_18.hex_10.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ImageCochainExists
import Theorems.hex_f4.hex_d4.Thm_GlobalTheory_EtC_Pair_cup_spec
import Theorems.hex_aa.hex_ac.Thm_GlobalTheory_EtC_Pair_aw_exists
import Theorems.hex_ec.hex_75.Thm_GlobalTheory_EtC_SemiMap_op_spec
import Theorems.hex_cf.hex_c6.Thm_GlobalTheory_EtC_SemiMap_image_exists

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex
open GlobalTheory GlobalTheory.EtC
open CupSpec
namespace GlobalTheory.EtC
theorem _root_.solution :
    (∀ {R : Type} [CommRing R] {I J K : Cx R} (μ : Pair I J K) (E : Spc) {n m k : ℤ} (hk : n + m = k)
      (α : Cocycle ((chains R).obj E) I n) (β : Cocycle ((chains R).obj E) J m),
      (∃ γ : Cocycle ((chains R).obj E) K k, μ.IsAW hk α.1 β.1 γ.1) ∧ ∀ γ : Cocycle ((chains R).obj E) K k,
        μ.IsAW hk α.1 β.1 γ.1 → μ.cup E hk (CohomologyClass.mk α) (CohomologyClass.mk β) = CohomologyClass.mk γ) ∧
    ∀ {S R : Type} [CommRing S] [CommRing R] {I : Cx S} {J : Cx R} (ρ : SemiMap I J) (E : Spc) (n : ℤ)
      (α : Cocycle ((chains S).obj E) I n),
      (∃ β : Cocycle ((chains R).obj E) J n, ρ.IsImage α.1 β.1) ∧ ∀ β : Cocycle ((chains R).obj E) J n,
        ρ.IsImage α.1 β.1 → ρ.op.app E n (CohomologyClass.mk α) = CohomologyClass.mk β :=
  ⟨fun μ E _ _ _ hk α β => ⟨μ.aw_exists E hk α β, μ.cup_spec E hk α β⟩,
    fun ρ E n α => ⟨ρ.image_exists E n α, ρ.op_spec E n α⟩⟩
end GlobalTheory.EtC

-- Prove2me | Definitions.hex_ea.hex_97.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZRowB
-- name    : Formalism_LocalRingCardinality_SpanPowerMembership_NZRowB
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-27T18:35:08.801927+00:00
-- url     : https://prove2.me/theorems/ea972aac-bab4-5f32-8ef9-9fb93f560957
-- title:
--   NZRow B
-- statement:
--   Definitions and structural lemmas for NZRow B, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/NZRowB.lean

import Definitions.hex_d3.hex_68.Def_Formalism_LocalRingCardinality_DataAmbForm
import Definitions.hex_3e.hex_dd.Def_Formalism_LocalRingCardinality_DataKap
import Definitions.hex_80.hex_09.Def_Formalism_LocalRingCardinality_DataDIVDefs
import Definitions.hex_10.hex_1a.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZRowA
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_ed.hex_f1.Thm_Formalism_GradedWeylDivisibility_CoeffHom_gen
import Theorems.hex_ef.hex_5e.Thm_Formalism_GradedWeylDivisibility_CoeffHom_one
import Theorems.hex_24.hex_8f.Thm_P2M_Formalism_BasicNotions_Examples__NZ_jB_basis_3f775679a4b7
import Theorems.hex_32.hex_bf.Thm_P2M_Formalism_BasicNotions_Examples__NZ_jB_gen_dd198de4182c
import Theorems.hex_b4.hex_fd.Thm_P2M_Formalism_BasicNotions_Examples__NZ_jB_lat_9c43534322f5
import Theorems.hex_e1.hex_ce.Thm_P2M_Formalism_BasicNotions_Examples__NZ_jB_norm_5b7b434168e4
import Theorems.hex_3b.hex_29.Thm_P2M_Formalism_BasicNotions_Examples__NZ_stdH_frames_91564ebb4ca5
import Theorems.hex_37.hex_5a.Thm_P2M_Formalism_BasicNotions_Examples__NZ_stdH_good_97378cacea4e

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.BasicNotions.Examples₂.NZ
open NumberField IsDedekindDomain Formalism.BasicNotions
section Gen
variable {D : D7} {EE : Type} [NormedAddCommGroup EE] [InnerProductSpace ℂ EE]
  [FiniteDimensional ℂ EE] (S : RowSide D EE)
end Gen
structure CentralCharacterOne (D : D7) where
  χ : Subalgebra.center ℂ (MonoidAlgebra ℂ (G0g D.nd)) →ₐ[ℂ] ℂ
  cen : D.ntypes.e0 ∈ Subalgebra.center ℂ (MonoidAlgebra ℂ (G0g D.nd))
  one : χ ⟨D.ntypes.e0, cen⟩ = 1
section Std
variable (D : D7) (c : CentralCharacterOne D) {EE : Type} [NormedAddCommGroup EE] [InnerProductSpace ℂ EE]
  [FiniteDimensional ℂ EE] {n : ℕ} (b : OrthonormalBasis (Fin n) ℂ EE)
def stdSide : RowSide D EE where
  Amb := fun _ => EE
  Mult := fun _ _ => EE
  multZero := fun _ => LinearIsometryEquiv.refl ℂ EE
  multTop := fun _ => LinearIsometryEquiv.refl ℂ EE
  io := fun _ _ => LinearMap.id
  Mtilde := fun _ => oB b _
  cen := fun _ => (Algebra.ofId ℂ (Module.End ℂ EE)).comp c.χ
  eOp := fun _ => LinearMap.id
  eOp_idem := fun _ => rfl
  eOp_sa := fun _ _ _ => rfl
  eOp_tie := fun _ => by
    rw [dif_pos c.cen]
    show LinearMap.id = algebraMap ℂ (Module.End ℂ EE) (c.χ ⟨D.ntypes.e0, c.cen⟩)
    rw [c.one, map_one]; rfl
  RR := stdH D.what₂.LL n
  RR_frames := stdH_frames _ n
  jEE := jB D.what₂.embLL b
  jEE_basis := jB_basis _ b
  jEE_norm := jB_norm _ b
end Std
def OFull (D : D7) : Prop := ∀ z : D.what₂.LL, (∃ y, D.what₂.OtoLL y = z) ↔ ∃ c : 𝓞 D.what₂.LL, z = (c : D.what₂.LL)
section Std2
variable (D : D7) (c : CentralCharacterOne D) (hO : OFull D) {EE : Type} [NormedAddCommGroup EE] [InnerProductSpace ℂ EE]
  [FiniteDimensional ℂ EE] {n : ℕ} (b : OrthonormalBasis (Fin n) ℂ EE)
def ambOf (S : RowSide D EE) (m : D.what₂.Tup → ℕ) (bA : ∀ μ, OrthonormalBasis (Fin (m μ)) ℂ (S.Amb μ))
    (hg : ∀ μ, (S.Mtilde μ).gen = genB (bA μ)) : AmbForm D S where
  MtH := fun μ => stdH D.what₂.LL (m μ)
  jAmb := fun μ => jB D.what₂.embLL (bA μ)
  MtH_good := fun μ _ => stdH_good _ _
  jAmb_basis := fun μ _ => jB_basis _ _
  jAmb_lat := fun μ _ x => by rw [hg]; exact jB_lat _ _ x
  jAmb_gen := fun μ _ => by rw [hg]; exact jB_gen _ _
  jAmb_norm := fun μ _ => jB_norm _ _
def standardBaseSide : BaseLevelRowSide D := ⟨stdSide D c D.what₂.onb0⟩
def standardAmbientForm : AmbForm D (standardBaseSide D c).s := ambOf D _ (fun _ => D.what₂.D0) (fun _ => D.what₂.onb0) (fun _ => rfl)
end Std2
end Formalism.BasicNotions.Examples₂.NZ



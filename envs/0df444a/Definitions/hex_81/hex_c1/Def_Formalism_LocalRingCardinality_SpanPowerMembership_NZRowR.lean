-- Prove2me | Definitions.hex_81.hex_c1.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZRowR
-- name    : Formalism_LocalRingCardinality_SpanPowerMembership_NZRowR
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-04T08:51:27.08198+00:00
-- url     : https://prove2.me/theorems/81c12728-d23d-5053-aa11-3c4b2e941ab5
-- title:
--   NZRow R
-- statement:
--   Definitions and structural lemmas for NZRow R, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/NZRowR.lean

import Definitions.hex_ec.hex_d6.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZRowQ
import Theorems.hex_93.hex_00.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_Equi_trans
import Theorems.hex_ef.hex_5e.Thm_Formalism_GradedWeylDivisibility_CoeffHom_one
import Theorems.hex_24.hex_8f.Thm_P2M_Formalism_BasicNotions_Examples__NZ_jB_basis_3f775679a4b7
import Theorems.hex_e1.hex_ce.Thm_P2M_Formalism_BasicNotions_Examples__NZ_jB_norm_5b7b434168e4
import Theorems.hex_4e.hex_c7.Thm_P2M_Formalism_BasicNotions_Examples__NZ_projection_idem_8c7ed376f1e0
import Theorems.hex_bb.hex_34.Thm_P2M_Formalism_BasicNotions_Examples__NZ_projection_isSelfAdjoint_b74053d88d9c
import Theorems.hex_3b.hex_29.Thm_P2M_Formalism_BasicNotions_Examples__NZ_stdH_frames_91564ebb4ca5
import Theorems.hex_db.hex_52.Thm_P2M_Formalism_BasicNotions_Examples__NZ_twoChar_apply_c50b37c0fad5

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
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.BasicNotions.Examples₂
variable (D : D7) (c : CentralCharacterOne D)
  (χ0 : Subalgebra.center ℂ (MonoidAlgebra ℂ (G0g D.nd)) →ₐ[ℂ] ℂ) (h0 : χ0 ⟨D.ntypes.e0, c.cen⟩ = 0)
  (hm : D.R.m ≠ 0) {n : ℕ} {EE : Type} [NormedAddCommGroup EE] [InnerProductSpace ℂ EE]
  [FiniteDimensional ℂ EE] (b : OrthonormalBasis (Fin n) ℂ EE) (a n1 : ℕ) (hn : n ≤ n1) (h1 : n1 ≤ a)
def projSide : RowSide D EE where
  Amb := fun _ => En a
  Mult := fun _ j => MultT EE (En a) j
  instMult := fun _ j => MultT.nacg EE (En a) j
  instMulti := fun _ j => MultT.ips EE (En a) j
  instMultf := fun _ j => MultT.fd EE (En a) j
  multZero := fun _ => LinearIsometryEquiv.refl ℂ EE
  multTop := fun _ => castTop EE (En a) D.R.m hm
  io := fun _ j => ioT (prB b a (hn.trans h1)) j
  Mtilde := fun _ => oB (eb a) _
  cen := fun _ => twoChar c.χ χ0 (eP a n1) (projection_idem a n1)
  eOp := fun _ => eP a n1
  eOp_idem := fun _ => projection_idem a n1
  eOp_sa := fun _ => projection_isSelfAdjoint a n1
  eOp_tie := fun _ => by
    rw [dif_pos c.cen, twoChar_apply, c.one, h0, one_smul, zero_smul, add_zero]
  RR := stdH D.what₂.LL n
  RR_frames := stdH_frames _ n
  jEE := jB D.what₂.embLL b
  jEE_basis := jB_basis _ b
  jEE_norm := jB_norm _ b
local notation "PS" => (projSide D c χ0 h0 hm b a n1 hn h1)
variable (hO : OFull D)
def projSide_amb : AmbForm D PS := ambOf D _ (fun _ => a) (fun _ => eb a) (fun _ => rfl)
end Formalism.BasicNotions.Examples₂.NZ



-- Prove2me | Definitions.hex_36.hex_3e.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_InertiaGaloisSymmetry_OfRawToHostRaw
-- name    : Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_InertiaGaloisSymmetry_OfRawToHostRaw
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-25T06:01:38.443707+00:00
-- url     : https://prove2.me/theorems/363e0371-9b6a-476d-9dbc-2e04f7aeb486
-- title:
--   Of Raw To Host Raw
-- statement:
--   Definitions and structural lemmas for Of Raw To Host Raw, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/RamificationFrobenius/TotientGaloisClasses/InertiaGaloisSymmetry/OfRawToHostRaw.lean

import Definitions.hex_69.hex_1b.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_InertiaGaloisSymmetry_CycAll
import Definitions.hex_f0.hex_61.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_InertiaGaloisSymmetry_Imports
import Definitions.hex_7f.hex_e8.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_InertiaGaloisSymmetry_DvdDiscrOfInertia
import Theorems.hex_0a.hex_5e.Thm_Formalism_FrobeniusOrbits_Final_cmType
import Theorems.hex_e6.hex_ba.Thm_Formalism_FrobeniusOrbits_Final_frob
import Theorems.hex_18.hex_c4.Thm_Formalism_FrobeniusOrbits_Final_splitK
import Theorems.hex_d0.hex_d2.Thm_Formalism_HC_D7_inertia_d
import Theorems.hex_58.hex_6e.Thm_Formalism_HC_Der_art_ch
import Theorems.hex_fc.hex_43.Thm_Formalism_HC_Der_art_surj
import Theorems.hex_38.hex_0c.Thm_Formalism_HC_Der_cm
import Theorems.hex_78.hex_08.Thm_Formalism_HC_Der_cmType
import Theorems.hex_0e.hex_17.Thm_Formalism_HC_Der_conj_iff
import Theorems.hex_0e.hex_c5.Thm_Formalism_HC_Der_decomp
import Theorems.hex_2a.hex_16.Thm_Formalism_HC_Der_decompConj
import Theorems.hex_78.hex_46.Thm_Formalism_HC_Der_decomp_typeI
import Theorems.hex_10.hex_24.Thm_Formalism_HC_Der_diffSupport
import Theorems.hex_72.hex_1b.Thm_Formalism_HC_Der_discr_primes
import Theorems.hex_26.hex_4f.Thm_Formalism_HC_Der_discr_sq
import Theorems.hex_9c.hex_ba.Thm_Formalism_HC_Der_eta
import Theorems.hex_f7.hex_20.Thm_Formalism_HC_Der_finrank_E
import Theorems.hex_89.hex_4c.Thm_Formalism_HC_Der_finrank_F
import Theorems.hex_8c.hex_42.Thm_Formalism_HC_Der_frob
import Theorems.hex_2e.hex_31.Thm_Formalism_HC_Der_frob_any
import Theorems.hex_e1.hex_45.Thm_Formalism_HC_Der_hostCore
import Theorems.hex_1d.hex_5a.Thm_Formalism_HC_Der_inertia
import Theorems.hex_7d.hex_a3.Thm_Formalism_HC_Der_inertia_d
import Theorems.hex_eb.hex_3a.Thm_Formalism_HC_Der_mem_F
import Theorems.hex_0b.hex_55.Thm_Formalism_HC_Der_norm_mu
import Theorems.hex_7c.hex_91.Thm_Formalism_HC_Der_ordinary
import Theorems.hex_23.hex_f7.Thm_Formalism_HC_Der_principal
import Theorems.hex_67.hex_b9.Thm_Formalism_HC_Der_ps_d
import Theorems.hex_f6.hex_d7.Thm_Formalism_HC_Der_ps_root
import Theorems.hex_0f.hex_f0.Thm_Formalism_HC_Der_rd_ge
import Theorems.hex_1d.hex_ef.Thm_Formalism_HC_Der_rd_le
import Theorems.hex_ca.hex_57.Thm_Formalism_HC_Der_rd_sq_ge
import Theorems.hex_07.hex_9c.Thm_Formalism_HC_Der_splitK
import Theorems.hex_e6.hex_8d.Thm_Formalism_HC_Der_unimodular
import Theorems.hex_b9.hex_3a.Thm_Formalism_HC_Der_unramEF
import Theorems.hex_8c.hex_53.Thm_Formalism_TwoAdicCyclotomicDecomposition_UnitConjugation_conj_iff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.HC
theorem HostRaw.der {φ : Frame} (H : HostRaw φ) : HostDer H :=
  have C := Der.hostCore H
  { art_surj := C.art_surj
    cm := C.cm
    conj_iff := C.conj_iff
    finrank_E := C.finrank_E
    finrank_F := C.finrank_F
    mem_F := C.mem_F
    cmType := Der.cmType H
    ps_root := Der.ps_root H
    art_ch := C.art_ch
    ps_d := C.ps_d
    frob := C.frob
    frob_any := C.frob_any
    inertia := C.inertia
    decomp := C.decomp
    inertia_d := C.inertia_d
    decomp_typeI := C.decomp_typeI
    decompConj := C.decompConj
    unramEF := C.unramEF
    splitK := Der.splitK H
    ordinary := Der.ordinary H C
    eta := Der.eta H C
    diffSupport := Der.diffSupport H C
    principal := Der.principal H C
    unimodular := Der.unimodular H
    discr_sq := Der.discr_sq H C
    discr_primes := Der.discr_primes H C
    rd_ge := Der.rd_ge H C
    rd_le := Der.rd_le H
    rd_sq_ge := Der.rd_sq_ge H C
    norm_mu := Der.norm_mu H C }
def HostAx.ofRaw {φ : Frame} (H : HostRaw φ) : HostAx φ := ⟨H, H.der⟩
end Formalism.HC
end



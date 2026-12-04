-- Prove2me | Definitions.hex_c3.hex_4e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IntegralityAtPrimeLattices_IntegralityAtFormsOfIncrements
-- name    : Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IntegralityAtPrimeLattices_IntegralityAtFormsOfIncrements
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-03T16:44:05.811722+00:00
-- url     : https://prove2.me/theorems/c34e3be3-7b44-520a-b026-813e0fd7acdb
-- title:
--   Integrality At Forms Of Increments
-- statement:
--   Definitions and structural lemmas for Integrality At Forms Of Increments, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/IntegralityAtPrimeLattices/IntegralityAtFormsOfIncrements.lean

import Definitions.hex_d1.hex_b0.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IntegralityAtPrimeLattices_Development
import Theorems.hex_68.hex_88.Thm_Formalism_G0_AllButLESmithP_up
import Theorems.hex_d6.hex_e7.Thm_Formalism_L2_Forms_Forms0_dn
import Theorems.hex_25.hex_35.Thm_Formalism_L2_Forms_Forms0_up
import Theorems.hex_92.hex_63.Thm_Formalism_L2_Forms_FormsTied_dn
import Theorems.hex_59.hex_86.Thm_Formalism_L2_Forms_FormsTied_up
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_86.hex_b0.Thm_Formalism_MainNotions_Lnk_up
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace PI.UnitaryGroupMassFormula.IAT
open Formalism.BasicNotions Formalism.MainNotions.product_first_zeroth_parts Formalism.L2.Forms Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.LocalLatticeBases NumberField Classical IsDedekindDomain
variable {D : D7} {u : D.what₂.Word}
def ValSc (T : Forms0 D u) (w : D.what₂.places.Pl) (c : (D.mem u).C.cls 0) (h : (D.mem u).C.Y 0 → ℂ) : Prop :=
  ∀ B : GL (Fin (D.R.N 0)) D.host.E,
    IsLocBasis (D.mem u).A.T (Ld D u 0 (Nat.zero_le _) c : Set _) B →
    ∃ P ∈ Formalism.L2.Forms.IntSpan D w ((D.fm u).lam 0), ∀ z, h z =
      fnOf _ (shiftOf (lamT u 0)) (atInf (embT D) (B⁻¹ : GL (Fin (D.R.N 0)) D.host.E).1) P (T.val0.eY z)
def ValBc (T : Forms0 D u) (w : D.what₂.places.Pl) (v : (D.mem u).A.vT) (c : (D.mem u).C.cls 0)
    (h : (D.mem u).C.Y 0 → ℂ) : Prop :=
  ∀ B B' : GL (Fin (D.R.N 0)) D.host.E,
    IsLocBasis (D.mem u).A.T (Ld D u 0 (Nat.zero_le _) c : Set _) B →
    IsLocBasis (D.mem u).A.T (Lk T.atT 0 (Nat.zero_le _) v c : Set _) B' →
    ∃ P ∈ Formalism.L2.Forms.IntSpan D w ((D.fm u).lam 0), ∀ z, h z =
      fnOf _ (shiftOf (lamT u 0))
        (fun τ => if τ = (D.fm u).tauOf w v then atInf (embT D) (B'⁻¹ : GL (Fin (D.R.N 0)) D.host.E).1 τ
          else atInf (embT D) (B⁻¹ : GL (Fin (D.R.N 0)) D.host.E).1 τ) P (T.val0.eY z)
def UpIncInt0 (T : Forms0 D u) : Prop :=
  ∀ w, OverT D u w → (D.fm u).seenP w = true → ∀ v c (x : (D.fm u).lv 0 v c), (D.fm u).fv 0 v c x = 1 →
    ∀ h, ValBc T w v ((D.fm u).up 0 v c x) h → ValSc T w c ((D.fm u).upT 0 v c x h)
def DnIncInt0 (T : Forms0 D u) : Prop :=
  ∀ w, OverT D u w → (D.fm u).seenP w = true → ∀ v c (g : Module.Dual ((D.mem u).A.Fv v) ((D.fm u).lk 0 v c)),
    g ((D.fm u).te 0 v c) = 1 →
    ∀ h, ValSc T w ((D.fm u).dn 0 v c g) h → ValBc T w v c ((D.fm u).dnT 0 v c g h)
end PI.UnitaryGroupMassFormula.IAT
end



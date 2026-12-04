-- Prove2me | Definitions.hex_d1.hex_b0.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IntegralityAtPrimeLattices_Development
-- name    : Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IntegralityAtPrimeLattices_Development
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-03T16:25:41.002785+00:00
-- url     : https://prove2.me/theorems/d1b00efa-ccea-56fb-99f7-5bb6ddcc1a19
-- title:
--   Development
-- statement:
--   Definitions and structural lemmas for Development, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/IntegralityAtPrimeLattices/Development.lean

import Definitions.hex_b9.hex_b0.Def_Formalism_SharpRestriction_GlobalSchurBounds_IntegralityOfRationalityLocal
import Definitions.hex_de.hex_d2.Def_Formalism_LocalToGlobal_GroupLattices_Joint0
import Definitions.hex_f5.hex_f9.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_DiagonalSlopes_CharacterFiniteLevelZeroOfForms
import Definitions.hex_63.hex_12.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_PBwLocInd
import Definitions.hex_21.hex_26.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_DiamondPreservesRationalFormZero
import Definitions.hex_03.hex_e2.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_CongruenceNoKernelOfHeckeRamified
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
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
def ValuesIntegralAllBases (T : Forms0 D u) (w : D.what₂.places.Pl) (φ : Fn D u 0) : Prop :=
  ∀ (c : (D.mem u).C.cls 0) (B : GL (Fin (D.R.N 0)) D.host.E),
    IsLocBasis (D.mem u).A.T (Ld D u 0 (Nat.zero_le _) c : Set _) B →
    ∃ P ∈ Formalism.L2.Forms.IntSpan D w ((D.fm u).lam 0), ∀ z, φ c z =
      fnOf _ (shiftOf (lamT u 0)) (atInf (embT D) (B⁻¹ : GL (Fin (D.R.N 0)) D.host.E).1) P (T.val0.eY z)
def ValuesIntegralNeighbourBases (T : Forms0 D u) (w : D.what₂.places.Pl) (v : (D.mem u).A.vT) (φ : Fn D u 0) : Prop :=
  ∀ (c : (D.mem u).C.cls 0) (B B' : GL (Fin (D.R.N 0)) D.host.E),
    IsLocBasis (D.mem u).A.T (Ld D u 0 (Nat.zero_le _) c : Set _) B →
    IsLocBasis (D.mem u).A.T (Lk T.atT 0 (Nat.zero_le _) v c : Set _) B' →
    ∃ P ∈ Formalism.L2.Forms.IntSpan D w ((D.fm u).lam 0), ∀ z, φ c z =
      fnOf _ (shiftOf (lamT u 0))
        (fun τ => if τ = (D.fm u).tauOf w v then atInf (embT D) (B'⁻¹ : GL (Fin (D.R.N 0)) D.host.E).1 τ
          else atInf (embT D) (B⁻¹ : GL (Fin (D.R.N 0)) D.host.E).1 τ) P (T.val0.eY z)
def UpValInt0 (T : Forms0 D u) : Prop :=
  ∀ w, OverT D u w → (D.fm u).seenP w = true → ∀ v (x : Vl D u 0),
    ValuesIntegralNeighbourBases T w v ((D.fm u).emb 0 x) → ValuesIntegralAllBases T w (Uop D u 0 v ((D.fm u).emb 0 x))
def DnValInt0 (T : Forms0 D u) : Prop :=
  ∀ w, OverT D u w → (D.fm u).seenP w = true → ∀ v (x : Vl D u 0),
    ValuesIntegralAllBases T w ((D.fm u).emb 0 x) → ValuesIntegralNeighbourBases T w v (Dop D u 0 v ((D.fm u).emb 0 x))
end PI.UnitaryGroupMassFormula.IAT
end



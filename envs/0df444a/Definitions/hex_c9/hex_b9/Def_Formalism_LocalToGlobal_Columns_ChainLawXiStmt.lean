-- Prove2me | Definitions.hex_c9.hex_b9.Def_Formalism_LocalToGlobal_Columns_ChainLawXiStmt
-- name    : Formalism_LocalToGlobal_Columns_ChainLawXiStmt
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-04T00:03:40.474427+00:00
-- url     : https://prove2.me/theorems/c9b9917d-4d07-560c-ae75-bbc2561946e7
-- title:
--   Chain Law Xi Stmt
-- statement:
--   Definitions and structural lemmas for Chain Law Xi Stmt, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/ChainLawXiStmt.lean

import Definitions.hex_18.hex_90.Def_Formalism_LocalToGlobal_Columns_ChainLawExt
import Definitions.hex_dc.hex_b5.Def_Formalism_LocalToGlobal_Columns_ChainLawPhi
import Theorems.hex_ac.hex_e8.Thm_Formalism_L2_Col_SameAt_symm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
noncomputable section
namespace Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV
section XiE1
variable {X : Fields} {Pr : Primes X} {R : Ranks} (Ch : Chars X Pr R.m)
  (sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)) {S : Set ℕ}
  (mu : Tup X.F X.E X.K S) (cst : LocCst X (rowSG Pr sel mu))
def FirstUnfoldingJInvarianceLaw (i : ℕ) : Prop :=
  ∀ (P : rowSG Pr sel mu), P.1 ∈ Pr.vGs → ∀ (κ : Sp X.E (R.N i) ≃ₗ[X.E] Sp X.E (R.N i)) (κ' : Sp X.E (R.N (i + 1)) ≃ₗ[X.E] Sp X.E (R.N (i + 1))),
    κ ∈ GLint X.E (R.N i) P.1 → κ' ∈ GLint X.E (R.N (i + 1)) P.1 →
    clL_ext (cOf R i) κ ∈ LocE.JGsym P.1 (qOf P.1) R.k R.rS R.r R.t (R.N i) (cOf R i) →
    clL_ext (cOf R (i + 1)) κ' ∈ LocE.JGsym P.1 (qOf P.1) R.k R.rS R.r R.t (R.N (i + 1)) (cOf R (i + 1)) →
    ∀ y : HomE X.E (R.N i) (R.N (i + 1)),
      E1at Ch sel mu cst i P 1 1 (κ'.symm.toLinearMap ∘ₗ y ∘ₗ κ.toLinearMap) =
        LocE.lamGBS (qOf P.1) (psi0P Ch P.1) (chiP Ch P.1) R.k R.r R.t (i + 1) (R.N (i + 1)) (cOf R (i + 1))
            (clL_ext (cOf R (i + 1)) κ'.symm).toLinearMap *
          (LocE.unitV (chiP Ch P.1 i) ((LinearEquiv.det κ'.symm : X.Eˣ) : X.E))⁻¹ *
          (LocE.lamGBS (qOf P.1) (psi0P Ch P.1) (chiP Ch P.1) R.k R.r R.t i (R.N i) (cOf R i) (clL_ext (cOf R i) κ).toLinearMap *
            (LocE.unitV (chiP Ch P.1 i) ((LinearEquiv.det κ : X.Eˣ) : X.E))⁻¹) *
          E1at Ch sel mu cst i P 1 1 y
def XiTgtLaw (i : ℕ) : Prop :=
  ∀ (P : rowSG Pr sel mu), P.1 ∈ Pr.vGs → ∀ κ' : Sp X.E (R.N (i + 1)) ≃ₗ[X.E] Sp X.E (R.N (i + 1)), κ' ∈ GLint X.E (R.N (i + 1)) P.1 →
    clL_ext (cOf R (i + 1)) κ' ∈ LocE.JGsym P.1 (qOf P.1) R.k R.rS R.r R.t (R.N (i + 1)) (cOf R (i + 1)) →
    ∀ w : HomE X.E (R.N i) (R.N (i + 1)),
      Loc.E1 (n' := R.N i) (c' := cOf R i) (n := R.N (i + 1)) (c := cOf R (i + 1)) (cst.psi P) (LocE.valsQ X.E (qOf P.1) cst.A cst.B)
          (((qOf P.1 : X.K) ^ cst.B)⁻¹) (PhiAt Ch mu cst.sharp i P.1) (κ'.symm.toLinearMap ∘ₗ w) =
        Loc.E1 (n' := R.N i) (c' := cOf R i) (n := R.N (i + 1)) (c := cOf R (i + 1)) (cst.psi P) (LocE.valsQ X.E (qOf P.1) cst.A cst.B)
          (((qOf P.1 : X.K) ^ cst.B)⁻¹)
          (fun x => PhiAt Ch mu cst.sharp i P.1 ((clL_ext (cOf R (i + 1)) κ'.symm).toLinearMap ∘ₗ x)) w
end XiE1
end Formalism.L2.Col



-- Prove2me | Definitions.hex_ff.hex_ed.Def_Formalism_LocalToGlobal_Columns_CpTopEquivOnOf
-- name    : Formalism_LocalToGlobal_Columns_CpTopEquivOnOf
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-04T01:22:11.352909+00:00
-- url     : https://prove2.me/theorems/ffedf427-a410-5cda-a721-5cb2667ac8bb
-- title:
--   Cp Top Equiv On Of
-- statement:
--   Definitions and structural lemmas for Cp Top Equiv On Of, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/CpTopEquivOnOf.lean

import Definitions.hex_d8.hex_eb.Def_Formalism_LocalToGlobal_Columns_XtSumSingle
import Definitions.hex_f1.hex_a1.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_KerEquivConcrete
import Theorems.hex_55.hex_bd.Thm_UpperTheory_MUQ_mu

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module Matrix
noncomputable section
namespace Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Ker
section Inv
variable {X : Fields} {Pr : Primes X} {R : Ranks} (Ch : Chars X Pr R.m)
  (sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)) {S : Set ℕ}
  (mu : Tup X.F X.E X.K S) (cst : LocCst X (rowSG Pr sel mu)) {u : Pr.Word}
end Inv
section Thm
variable {X : Fields} {Pr : Primes X} {R : Ranks} (W : Wts X Pr.Word R) (Ch : Chars X Pr R.m)
  (sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)) {S : Set ℕ}
  (mu : Tup X.F X.E X.K S) (cst : LocCst X (rowSG Pr sel mu)) (L : ChIdx X Pr R (QE sel (mu : Chr X.F X.E X.K)))
  {u : Pr.Word} {m2 : ℕ}
def CpTopEquivOn (T : ChTh W sel mu u m2) (b : L.β (m2 + 1)) (hY : YbHyp (R := R) sel mu cst L u m2 b)
    (Λm : LevFam X.E X.K (R.N (m2 + 1 + 1)) Pr.vGs) (Θm : LevQFam X.E X.K (R.N (m2 + 1 + 1)) (QE sel (mu : Chr X.F X.E X.K))) : Prop :=
  CplEq2On (S := midGSD W sel mu L u m2 b) (S₁ := frmGSD (colValF W sel mu u (m2 + 1 + 1)) Λm Θm) (ybCpl W sel mu cst L u m2 b hY)
    (fun p Y p' => cpTopK W Ch sel mu cst T (m2 + 1) p Y p')
variable {W Ch sel mu cst L}
end Thm
end Formalism.L2.Col



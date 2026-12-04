-- Prove2me | solution 1 for Formalism.L2.Col.ciJat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T23:26:52.230484+00:00
-- url     : https://prove2.me/submissions/57b88ac3-30fb-4e60-a46d-516868a21fc5

import Mathlib
import Definitions.hex_29.hex_90.Def_Formalism_LocalToGlobal_Columns_FiniteSumNonzeroLargeDepth
import Definitions.hex_f8.hex_ab.Def_Formalism_LocalToGlobal_Columns_NonDeg
import Definitions.hex_f1.hex_20.Def_Formalism_LocalToGlobal_Columns_CyclotomicIsCyclotomicExtension
import Definitions.hex_18.hex_a3.Def_Formalism_LocalToGlobal_Columns_AtTOwedC
import Definitions.hex_18.hex_90.Def_Formalism_LocalToGlobal_Columns_ChainInst

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV
variable {X : Fields} {Pr : Primes X} (Ch : Chars X Pr Examples₂.R0.m)
namespace Formalism.L2.Col
theorem _root_.solution (j : ℕ) {w : HeightOneSpectrum (𝓞 X.E)} (hw : w ∈ Pr.vGs) :
    Jat (Pr := Pr) (R := Examples₂.R0) false j w = LocE.JG w (qOf w) Examples₂.R0.k Examples₂.R0.r Examples₂.R0.t (Examples₂.R0.N j) (cOf Examples₂.R0 j) := by
  unfold Jat
  rw [if_pos hw]
  rfl
end Formalism.L2.Col

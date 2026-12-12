-- Prove2me | Definitions.hex_c5.hex_b2.Def_Formalism_LocalToGlobal_Columns_KernelEquivCharacterTrivialTuple
-- name    : Formalism_LocalToGlobal_Columns_KernelEquivCharacterTrivialTuple
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-12T11:33:47.309748+00:00
-- url     : https://prove2.me/theorems/c5b23795-53b9-555f-8a19-fadffc23bd21
-- title:
--   Kernel Equiv Character Trivial Tuple
-- statement:
--   Definitions and structural lemmas for Kernel Equiv Character Trivial Tuple, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/KernelEquivCharacterTrivialTuple.lean

import Definitions.hex_61.hex_f0.Def_Formalism_LocalToGlobal_Columns_KerRefArgDUnf
import Definitions.hex_40.hex_bf.Def_Formalism_LocalToGlobal_Columns_ChainLawPhiTop
import Definitions.hex_57.hex_01.Def_Formalism_LocalToGlobal_Columns_ChainTwKer
import Definitions.hex_a2.hex_e0.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_RkEqcar
import Definitions.hex_72.hex_98.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_RkVolLaHyp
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
section Car
variable {D : Formalism.L2.Ker.Car} {X : Fields} {Pr : Primes X} {R : Ranks} (W : Wts X Pr.Word R) (Ch : Chars X Pr R.m)
  (sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)) {S : Set ℕ} (mu : Tup X.F X.E X.K S)
  (s : Cd.Seam D X) {cc : Ideal (𝓞 D.host.K)} {δ : ℂ} (B : Cd.Base D cc δ) (χ : Cd.TaylorLogMetric.IdE D → ℂ) (cD : D.what₂.Tau → ℂ) (u : Pr.Word) {m2 : ℕ}
structure CarNum : Prop where
  hS : (∀ l ∈ D.host.small, l ∈ S) ∧ D.host.q ∈ S ∧ D.host.d ∈ S ∧ Pr.T u ∈ S ∧ (∀ i, Pr.g i ∈ S)
  hSc : ∀ p : ℕ, p.Prime → p ∣ Ideal.absNorm cc → p ∈ S
  hT : Pr.T u ∉ D.host.small ∧ Pr.T u ≠ D.host.q ∧ Pr.T u ≠ D.host.d ∧ (Pr.T u).Coprime (Ideal.absNorm cc)
  hg : ∀ i, Pr.g i ∉ D.host.small ∧ Pr.g i ≠ D.host.q ∧ Pr.g i ≠ D.host.d ∧ (Pr.g i).Coprime (Ideal.absNorm cc)
variable {W Ch sel mu}
end Car
end Formalism.L2.Col



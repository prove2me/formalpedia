-- Prove2me | Definitions.hex_71.hex_9f.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_BaseCh
-- name    : Formalism_LocalToGlobal_Columns_CoefficientsModP_BaseCh
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-28T07:21:48.085106+00:00
-- url     : https://prove2.me/theorems/719f059e-38e9-4c6f-8922-a3729c191fa0
-- title:
--   Base Ch
-- statement:
--   Definitions and structural lemmas for Base Ch, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/CoefficientsModP/BaseCh.lean

import Definitions.hex_d0.hex_a0.Def_Formalism_LocalToGlobal_Columns_CoefModX
import Definitions.hex_69.hex_ca.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_FkPderivBlockEmbNe
import Definitions.hex_01.hex_1b.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_NablaIndependenceHolds
import Definitions.hex_c2.hex_9d.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_TauLatticeLatticeHolds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial NumberField IsDedekindDomain
open scoped Matrix
noncomputable section
namespace Formalism.L2.DIV
open Formalism.BasicNotions
section Fields
variable {K K' : Type} [Field K] [Field K'] (j : K →+* K')
variable {ι : Type} [Fintype ι] {n : ℕ}
end Fields
section Act
end Act
section Places
variable {K K' : Type} [Field K] [NumberField K] [Field K'] [NumberField K'] (j : K →+* K')
abbrev bcO : 𝓞 K →+* 𝓞 K' := RingOfIntegers.mapRingHom j
def bcV {n : ℕ} (x : Fin n → K) : Fin n → K' := fun a => j (x a)
def bcBelow (w' : HeightOneSpectrum (𝓞 K')) : HeightOneSpectrum (𝓞 K) where
  asIdeal := w'.asIdeal.comap (bcO j)
  isPrime := Ideal.comap_isPrime _ _
  ne_bot := by
    intro h
    have h0 : Ideal.absNorm w'.asIdeal ≠ 0 := fun h0 => w'.ne_bot (Ideal.absNorm_eq_zero_iff.1 h0)
    have h1 : ((Ideal.absNorm w'.asIdeal : ℕ) : 𝓞 K) ∈ w'.asIdeal.comap (bcO j) := by
      rw [Ideal.mem_comap, map_natCast]
      exact Ideal.absNorm_mem _
    rw [h, Ideal.mem_bot] at h1
    exact h0 (by exact_mod_cast h1)
end Places
section LocBC
variable {K K' : Type} [Field K] [NumberField K] [Field K'] [NumberField K'] (j : K →+* K')
variable {ι : Type} [Fintype ι] {n : ℕ}
end LocBC
section Descent
variable {K K' : Type} [Field K] [NumberField K] [Field K'] [NumberField K'] (j : K →+* K')
end Descent
section Descent2
variable {K K' : Type} [Field K] [NumberField K] [Field K'] [NumberField K'] (j : K →+* K')
variable {ι : Type} [Fintype ι] {n : ℕ}
end Descent2
section AtE
variable {K : Type} [Field K] [NumberField K] {ι : Type} [Fintype ι] {n : ℕ}
variable {K' : Type} [Field K'] [NumberField K'] (j : K →+* K')
end AtE
end Formalism.L2.DIV



-- Prove2me | Definitions.hex_6c.hex_39.Def_Formalism_LocalToGlobal_Columns_AtTRank
-- name    : Formalism_LocalToGlobal_Columns_AtTRank
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-03T10:03:05.731367+00:00
-- url     : https://prove2.me/theorems/6c39772f-921b-5206-ba13-9120d7ba1882
-- title:
--   At TRank
-- statement:
--   Definitions and structural lemmas for At TRank, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/AtTRank.lean

import Mathlib
import Definitions.hex_71.hex_23.Def_Formalism_LocalToGlobal_Columns_AtTLemmas
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_e6.hex_79.Thm_Formalism_L2_Col_DecoSet_dia_smul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module
noncomputable section
namespace Formalism.L2.Col
namespace RamFun
variable {K : Type} [Field K] {ι : Type} [Fintype ι] [DecidableEq ι] {G : ι → Type} [∀ i, CommGroup (G i)]
  [∀ i, Fintype (G i)] {M : Type} [AddCommGroup M] [Module K M]
variable (K M) in

def trl (b : ∀ i, G i) : Module.End K ((∀ i, G i) → M) := LinearMap.funLeft K M fun c => b * c
variable (K M) in

def nmF (i : ι) : Module.End K ((∀ i, G i) → M) := ∑ g : G i, trl K M (Pi.mulSingle i g)
variable (K M G) in

def ramFun : Submodule K ((∀ i, G i) → M) := ⨅ i, LinearMap.ker (nmF K M (G := G) i)
variable (K M G) in

def offAlg (i : ι) : Submodule K (Module.End K ((∀ i, G i) → M)) :=
  Submodule.span K {x | ∃ b : ∀ i, G i, b i = 1 ∧ x = trl K M b}
section Trace
variable [FiniteDimensional K M]
end Trace
end RamFun
namespace RamFun
section Proj
variable {K : Type} [Field K] [CharZero K] {ι : Type} [Fintype ι] [DecidableEq ι] {G : ι → Type}
  [∀ i, CommGroup (G i)] [∀ i, Fintype (G i)] {M : Type} [AddCommGroup M] [Module K M]
variable (K M G) in

def eF (i : ι) : Module.End K ((∀ i, G i) → M) := 1 - ((Fintype.card (G i) : K)⁻¹) • nmF K M i
variable (K M G) in

def eL (l : List ι) : Module.End K ((∀ i, G i) → M) := (l.map (eF K G M)).prod
variable [FiniteDimensional K M]
end Proj
end RamFun
section ColsRank
open NumberField IsDedekindDomain Formalism.BasicNotions
variable {X : Fields} {Pr : Primes X} {R : Ranks} (W : Wts X Pr.Word R) (Ch : Chars X Pr R.m)
instance colDiaComm (u : Pr.Word) (j : ℕ) :
    SMulCommClass (DiaG X.E (Pr.vT u)) (colGSD W Ch u j).G (colGSD W Ch u j).D :=
  ⟨fun c a d => DecoSet.dia_smul c (FormG.incl (colLev Ch j) a) d⟩
@[reducible] def fintypeResU (P : HeightOneSpectrum (𝓞 X.E)) : Fintype (𝓞 X.E ⧸ P.asIdeal)ˣ := Fintype.ofFinite _
end ColsRank
end Formalism.L2.Col



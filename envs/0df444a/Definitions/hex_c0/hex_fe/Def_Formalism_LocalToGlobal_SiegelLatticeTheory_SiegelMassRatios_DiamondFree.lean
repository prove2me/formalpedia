-- Prove2me | Definitions.hex_c0.hex_fe.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_SiegelMassRatios_DiamondFree
-- name    : Formalism_LocalToGlobal_SiegelLatticeTheory_SiegelMassRatios_DiamondFree
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-03T13:34:12.492325+00:00
-- url     : https://prove2.me/theorems/c0fefeea-2ad3-563c-bedd-d297f7242f7e
-- title:
--   Diamond Free
-- statement:
--   Definitions and structural lemmas for Diamond Free, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/SiegelMassRatios/DiamondFree.lean

import Mathlib
import Definitions.hex_b4.hex_37.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_SiegelMassRatios_ClassAct
import Definitions.hex_f8.hex_ab.Def_Formalism_LocalToGlobal_Columns_NonDeg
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
namespace Formalism.L2.SG.DiamondFree
open Formalism.L2.Col Formalism.BasicNotions Formalism.HermitianLatticesTheory
namespace RamFunX
open Formalism.L2.Col.RamFun
variable (K : Type) [Field K] {ι : Type} [Fintype ι] [DecidableEq ι] (G : ι → Type) [∀ i, CommGroup (G i)]
  [∀ i, Fintype (G i)] (M : Type) [AddCommGroup M] [Module K M]
def fixF (i : ι) : Submodule K ((∀ i, G i) → M) :=
  ⨅ g : G i, LinearMap.ker (trl K M (Pi.mulSingle i g) - 1)
variable [CharZero K]
variable [FiniteDimensional K M]
end RamFunX
section Scalars
variable {E : Type} [Field E] [NumberField E] [StarRing E] {n : ℕ}
  {ST SG : Finset (HeightOneSpectrum (𝓞 E))}
end Scalars
section Cols
variable {X : Fields} {Pr : Primes X} {R : Ranks} (W : Wts X Pr.Word R) (Ch : Chars X Pr R.m)
def DiaFreeCols (u : Pr.Word) : Prop := (colGSD W Ch u 0).FreeOnCl (DiaG X.E (Pr.vT u))
def FixPart (u : Pr.Word) (P : {P // P ∈ Pr.vT u}) : Submodule X.K (MfV W Ch u) :=
  ⨅ c : (𝓞 X.E ⧸ P.1.asIdeal)ˣ, LinearMap.ker (diaOp W Ch u 0 P c - 1)
def FixedDimCols (u : Pr.Word) (P : {P // P ∈ Pr.vT u}) : Prop :=
  finrank X.K (FixPart W Ch u P) * (Pr.T u - 1) = finrank X.K (MfV W Ch u)
def IsDiamondFreeWord (u : Pr.Word) : Prop :=
  DiaFreeCols W Ch u ∧ ∀ P : {P // P ∈ Pr.vT u}, FixedDimCols W Ch u P
end Cols
end Formalism.L2.SG.DiamondFree



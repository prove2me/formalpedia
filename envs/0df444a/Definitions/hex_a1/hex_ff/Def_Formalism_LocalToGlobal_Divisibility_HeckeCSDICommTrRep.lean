-- Prove2me | Definitions.hex_a1.hex_ff.Def_Formalism_LocalToGlobal_Divisibility_HeckeCSDICommTrRep
-- name    : Formalism_LocalToGlobal_Divisibility_HeckeCSDICommTrRep
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-03T13:24:39.237205+00:00
-- url     : https://prove2.me/theorems/a1ff3554-1137-5f41-ae87-c6203ae9bc6a
-- title:
--   Hecke CSDIComm Tr Rep
-- statement:
--   Definitions and structural lemmas for Hecke CSDIComm Tr Rep, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Divisibility/HeckeCSDICommTrRep.lean

import Mathlib
import Definitions.hex_11.hex_9a.Def_Formalism_LocalToGlobal_Divisibility_TrivialExtensionSideWellFormed
import Definitions.hex_9a.hex_5b.Def_Formalism_LocalToGlobal_Divisibility_DivisionHeightBoundColumns
import Definitions.hex_72.hex_ce.Def_Formalism_LocalToGlobal_Columns_HeckeInert
import Definitions.hex_7a.hex_64.Def_Formalism_LocalToGlobal_Columns_HeckeInertLemmas
import Definitions.hex_ec.hex_01.Def_Formalism_LocalToGlobal_Columns_HeckeInertTr
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_3a.hex_64.Thm_Formalism_L2_Col_mtKOk
import Theorems.hex_3d.hex_b3.Thm_Formalism_L2_Col_mtildeKOk
import Theorems.hex_dc.hex_92.Thm_Formalism_L2_DIV_IsAbsIrrChar_conj
import Theorems.hex_98.hex_ca.Thm_Formalism_SLP_P_base

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain
open scoped Matrix ComplexOrder
noncomputable section
namespace Formalism.L2.DIV
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.DivisionValues Formalism.L2.Indef
section OffI
variable {E : Type} [Field E] [NumberField E] [StarRing E]
def offSubI (ST SG SG' : Finset (HeightOneSpectrum (𝓞 E))) (S0 : Set (HeightOneSpectrum (𝓞 E))) :
    Set (Col.LevOffI ST SG S0) :=
  {P | P.1 ∉ S0 ∪ (↑ST : Set (HeightOneSpectrum (𝓞 E))) ∪ (↑SG' : Set (HeightOneSpectrum (𝓞 E)))}
def offSubI.lev {ST SG SG' : Finset (HeightOneSpectrum (𝓞 E))} {S0 : Set (HeightOneSpectrum (𝓞 E))}
    (P : offSubI ST SG SG' S0) : Col.LevOffI ST SG' S0 :=
  ⟨P.1.1, P.1.2.1, P.1.2.2.1, P.2⟩
variable {K : Type} [Field K] [NumberField K] [StarRing K] {n : ℕ} {ST SG' : Finset (HeightOneSpectrum (𝓞 E))}
def heckeCSDI (S : Col.GSD K) (h : S.Ok) (c : Col.DecoPts S E n ST SG') (SG : Finset (HeightOneSpectrum (𝓞 E)))
    (S0 : Set (HeightOneSpectrum (𝓞 E))) :
    offSubI ST SG SG' S0 × List ℕ → Module.End K (S.toCSD h).Forms :=
  fun x => (S.res h).conj (Col.heckeFamI c S0 (offSubI.lev x.1, x.2))
variable (S : Col.GSD K) (h : S.Ok) (c : Col.DecoPts S E n ST SG') (SG : Finset (HeightOneSpectrum (𝓞 E)))
  (S0 : Set (HeightOneSpectrum (𝓞 E)))
end OffI
section TrI
variable {X : Col.Fields} {n : ℕ} {ST SG : Finset (HeightOneSpectrum (𝓞 X.E))}
  (C : Col.CoefPk X n (Col.DecoSet X.E n ST SG)) (Λ : Col.LevFam X.E X.K n SG)
end TrI
section Inst
variable {X : Col.Fields} {Pr : Col.Primes X} {R : Ranks} (W : Col.Wts X Pr.Word R) (Ch : Col.Chars X Pr R.m)
  (sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)) {S : Set ℕ} (hX : X.Ok)
def colIn3 (v0 : InfinitePlace X.K) (TU : Finset (Tup X.F X.E X.K S))
    (Xg : Finset (Col.G0 X.E Pr.vGs R.r → X.K)) (S0 : Set (HeightOneSpectrum (𝓞 X.E)))
    (xiVal : Tup X.F X.E X.K S → HeightOneSpectrum (𝓞 X.E) → X.Kˣ)
    (trIv : Fin R.m → (Col.LevOffI ∅ Pr.vGs S0 × List ℕ → X.K) → Col.LevOffI ∅ Pr.vGs S0 × List ℕ → X.K) :
    FamIn3 X.K (Col.G0 X.E Pr.vGs R.r) (Col.LevOff ∅ Pr.vGs S0) (Col.LevOffI ∅ Pr.vGs S0) (List ℕ) (TupF TU) R.m where
  A := colIn W Ch sel hX v0 TU Xg S0 xiVal
  okI := fun τ => offSubI ∅ Pr.vGs (Col.rowSG Pr sel τ.1) S0
  heckeRI := fun τ => heckeCSDI (Col.mtildeKGSD W Ch sel τ.1) (Col.mtildeKOk W Ch sel τ.1 hX) (formPts _ _) Pr.vGs S0
  heckeLI := fun j τ =>
    heckeCSDI (Col.mtKGSD W Ch sel τ.1 (j.1 + 1)) (Col.mtKOk W Ch sel τ.1 hX (j.1 + 1)) (formPts _ _) Pr.vGs S0
  trI := trIv
variable (v0 : InfinitePlace X.K) (TU : Finset (Tup X.F X.E X.K S))
  (Xg : Finset (Col.G0 X.E Pr.vGs R.r → X.K)) (S0 : Set (HeightOneSpectrum (𝓞 X.E)))
  (xiVal : Tup X.F X.E X.K S → HeightOneSpectrum (𝓞 X.E) → X.Kˣ)
  (trIv : Fin R.m → (Col.LevOffI ∅ Pr.vGs S0 × List ℕ → X.K) → Col.LevOffI ∅ Pr.vGs S0 × List ℕ → X.K)
def colFam3 : DefFam3 X.K (Col.G0 X.E Pr.vGs R.r) (Col.LevOff ∅ Pr.vGs S0) (Col.LevOffI ∅ Pr.vGs S0) (List ℕ) (TupF TU)
    (Fin R.m) :=
  (colIn3 W Ch sel hX v0 TU Xg S0 xiVal trIv).fam3
def colSide3 (P : Col.LevFam X.E X.K R.r Pr.vGs) (Zs : DefSub (colFam3 W Ch sel hX v0 TU Xg S0 xiVal trIv).amb3) :
    DefSide (colFam3 W Ch sel hX v0 TU Xg S0 xiVal trIv).base3 :=
  (colIn3 W Ch sel hX v0 TU Xg S0 xiVal trIv).side3 P.grp P.chr Zs
structure ColHyp3 : Prop where

  base : ColHyp W Ch sel v0 TU Xg S0

  commAllR : ∀ τ : TupF TU, Col.HeckeCommAll (rowPts W Ch sel τ.1) S0

  splitIR : ∀ τ : TupF TU, Col.HeckeFieldsInI (rowPts W Ch sel τ.1) S0

  commAllL : ∀ (j : Fin R.m) (τ : TupF TU), Col.HeckeCommAll (liftPts W Ch sel τ.1 (j.1 + 1)) S0

  splitIL : ∀ (j : Fin R.m) (τ : TupF TU), Col.HeckeFieldsInI (liftPts W Ch sel τ.1 (j.1 + 1)) S0
end Inst
end Formalism.L2.DIV



-- Prove2me | Definitions.hex_f1.hex_f0.Def_Formalism_LocalToGlobal_Divisibility_LiftLatInst
-- name    : Formalism_LocalToGlobal_Divisibility_LiftLatInst
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-03T10:30:49.051151+00:00
-- url     : https://prove2.me/theorems/f1f0e2f9-0107-52c8-b1b5-c4d610158353
-- title:
--   Lift Lat Inst
-- statement:
--   Definitions and structural lemmas for Lift Lat Inst, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Divisibility/LiftLatInst.lean

import Mathlib
import Definitions.hex_dd.hex_d9.Def_Formalism_LocalToGlobal_Divisibility_LiftLat
import Definitions.hex_ba.hex_73.Def_Formalism_LocalToGlobal_Columns_RowForms
import Definitions.hex_df.hex_2d.Def_Formalism_LocalToGlobal_Columns_RowFormsLemmas
import Definitions.hex_3b.hex_71.Def_Formalism_LocalToGlobal_Columns_HeckeSp
import Theorems.hex_3a.hex_64.Thm_Formalism_L2_Col_mtKOk
import Theorems.hex_3d.hex_b3.Thm_Formalism_L2_Col_mtildeKOk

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
section Pts
variable {X : Col.Fields} {n : ℕ} {ST SG : Finset (HeightOneSpectrum (𝓞 X.E))}
def formPts (C : Col.CoefPk X n (Col.DecoSet X.E n ST SG)) (Λ : Col.LevFam X.E X.K n SG) :
    Col.DecoPts (Col.formGSD C Λ) X.E n ST SG where
  pts := Equiv.refl _
  hom := Col.FormG.incl Λ
  pts_smul := fun _ _ => rfl
end Pts
section Off
variable {E : Type} [Field E] [NumberField E] [StarRing E]
def offSet (ST SG : Finset (HeightOneSpectrum (𝓞 E))) (S0 : Set (HeightOneSpectrum (𝓞 E))) :
    Set (HeightOneSpectrum (𝓞 E)) :=
  {P | conjIdeal (K := E) P.asIdeal ≠ P.asIdeal ∧
    P ∉ S0 ∪ (↑ST : Set (HeightOneSpectrum (𝓞 E))) ∪ (↑SG : Set (HeightOneSpectrum (𝓞 E))) ∧
    ∀ Q ∈ S0 ∪ (↑ST : Set (HeightOneSpectrum (𝓞 E))) ∪ (↑SG : Set (HeightOneSpectrum (𝓞 E))),
      Q.asIdeal ≠ conjIdeal (K := E) P.asIdeal}
def offSub (ST SG SG' : Finset (HeightOneSpectrum (𝓞 E))) (S0 : Set (HeightOneSpectrum (𝓞 E))) :
    Set (Col.LevOff ST SG S0) :=
  {P | P.1 ∈ offSet ST SG' S0}
variable {K : Type} [Field K] [NumberField K] [StarRing K] {n : ℕ}
  {ST SG' : Finset (HeightOneSpectrum (𝓞 E))}
def heckeCSD (S : Col.GSD K) (h : S.Ok) (c : Col.DecoPts S E n ST SG') (SG : Finset (HeightOneSpectrum (𝓞 E)))
    (S0 : Set (HeightOneSpectrum (𝓞 E))) :
    offSub ST SG SG' S0 × ℕ → Module.End K (S.toCSD h).Forms :=
  fun x => (S.res h).conj (Col.heckeFam c S0 (⟨x.1.1.1, x.1.2⟩, x.2))
end Off
section Inst
variable {X : Col.Fields} {Pr : Col.Primes X} {R : Ranks} (W : Col.Wts X Pr.Word R) (Ch : Col.Chars X Pr R.m)
  (sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)) {S : Set ℕ} (hX : X.Ok)
def TupF (TU : Finset (Tup X.F X.E X.K S)) : Type := {τ : Tup X.F X.E X.K S // τ = mu0 X.F X.E X.K S ∨ τ ∈ TU}
def mu0F (TU : Finset (Tup X.F X.E X.K S)) : TupF TU := ⟨mu0 X.F X.E X.K S, Or.inl rfl⟩
def colIn (v0 : InfinitePlace X.K) (TU : Finset (Tup X.F X.E X.K S))
    (Xg : Finset (Col.G0 X.E Pr.vGs R.r → X.K)) (S0 : Set (HeightOneSpectrum (𝓞 X.E)))
    (xiVal : Tup X.F X.E X.K S → HeightOneSpectrum (𝓞 X.E) → X.Kˣ) :
    FamIn X.K (Col.G0 X.E Pr.vGs R.r) (Col.LevOff ∅ Pr.vGs S0) (TupF TU) R.m where
  v0 := v0
  μ0 := mu0F TU
  X := Xg
  r := R.r
  t := R.t
  q := fun P => Col.SplitOff.q P
  muVal := fun j τ P => Ch.muVal j P.1 * xiVal τ.1 P.1
  etaVal := fun P => Ch.etaVal P.1
  ok := fun τ => offSub ∅ Pr.vGs (Col.rowSG Pr sel τ.1) S0
  MtildeCSD := fun τ => Col.MtildeKCSD W Ch sel τ.1 (Col.mtildeKOk W Ch sel τ.1 hX)
  leftGroupActionRight := fun τ => Col.g0Act W Ch sel τ.1 (Col.mtildeKOk W Ch sel τ.1 hX)
  heckeR := fun τ => heckeCSD (Col.mtildeKGSD W Ch sel τ.1) (Col.mtildeKOk W Ch sel τ.1 hX) (formPts _ _) Pr.vGs S0
  MtCSD := fun j τ => Col.MtKCSD W Ch sel τ.1 (j.1 + 1) (Col.mtKOk W Ch sel τ.1 hX (j.1 + 1))
  leftGroupActionLift := fun j τ => Col.unipotentRightActionOnForms W Ch sel τ.1 (j.1 + 1) (Col.mtKOk W Ch sel τ.1 hX (j.1 + 1))
  heckeL := fun j τ => heckeCSD (Col.mtKGSD W Ch sel τ.1 (j.1 + 1)) (Col.mtKOk W Ch sel τ.1 hX (j.1 + 1)) (formPts _ _) Pr.vGs S0
variable (v0 : InfinitePlace X.K) (TU : Finset (Tup X.F X.E X.K S))
  (Xg : Finset (Col.G0 X.E Pr.vGs R.r → X.K)) (S0 : Set (HeightOneSpectrum (𝓞 X.E)))
  (xiVal : Tup X.F X.E X.K S → HeightOneSpectrum (𝓞 X.E) → X.Kˣ)
def colFam : DefFam X.K (Col.G0 X.E Pr.vGs R.r) (Col.LevOff ∅ Pr.vGs S0) (TupF TU) (Fin R.m) :=
  (colIn W Ch sel hX v0 TU Xg S0 xiVal).fam
def colSide (P : Col.LevFam X.E X.K R.r Pr.vGs) (Zs : DefSub (colFam W Ch sel hX v0 TU Xg S0 xiVal).amb) :
    DefSide (colFam W Ch sel hX v0 TU Xg S0 xiVal).base :=
  (colIn W Ch sel hX v0 TU Xg S0 xiVal).side P.grp P.chr Zs
end Inst
end Formalism.L2.DIV



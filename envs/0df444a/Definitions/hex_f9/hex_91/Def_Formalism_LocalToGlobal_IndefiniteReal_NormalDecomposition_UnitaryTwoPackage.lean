-- Prove2me | Definitions.hex_f9.hex_91.Def_Formalism_LocalToGlobal_IndefiniteReal_NormalDecomposition_UnitaryTwoPackage
-- name    : Formalism_LocalToGlobal_IndefiniteReal_NormalDecomposition_UnitaryTwoPackage
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-03T14:05:16.140175+00:00
-- url     : https://prove2.me/theorems/f991e9d0-2fec-5643-883d-0af3f559d626
-- title:
--   Unitary Two Package
-- statement:
--   Definitions and structural lemmas for Unitary Two Package, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/NormalDecomposition/UnitaryTwoPackage.lean

import Mathlib
import Definitions.hex_70.hex_3e.Def_Formalism_LocalToGlobal_IndefiniteReal_NormalDecomposition_PairingCommutesLiftOperators
import Definitions.hex_aa.hex_e4.Def_Formalism_LocalToGlobal_IndefiniteReal_NormalDecomposition_Decomp
import Definitions.hex_75.hex_d0.Def_Formalism_LocalToGlobal_IndefiniteReal_RationalAdjoints_RangeAdjointRat
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain
open scoped InnerProductSpace
noncomputable section
namespace Formalism.IndefR.U2
open Formalism.DivisionValues Formalism.L2.Indef Formalism.L2.DIV Formalism.L2.Col Formalism.IndefR.Cx Formalism.IndefR.CxPass
variable {K : Type} [Field K] [NumberField K] [StarRing K]
variable {G : Type} [Group G] [Fintype G] {Pl0 I0 Ty T : Type} {m : ℕ}
def UnitaryTwoStatement : Prop :=
  ∀ (A3 : FamIn3 K G Pl0 I0 Ty T m) (X : CxData A3.fam3.amb3) (s : ℕ) (P0 : Subgroup G) (ψ0 : P0 →* Kˣ)
    (P1 : Subgroup G) (ψ1 : P1 →* Kˣ) (Dc : ∀ Zs : DefSub A3.fam3.amb3, DefCols (A3.side3 P1 ψ1 Zs))
    (Sp : ∀ Zs : DefSub A3.fam3.amb3, SPer (Dc Zs)) (Zsc : DefSub A3.fam3.amb3 → IndefScale A3.fam3.base3)
    (hW : ∀ j t, (A3.liftI j t).OpIx → Module.End ℂ (X.W j)) (gW : ∀ j, Representation ℂ G (X.W j)),
    A3.fam3.Ok3 s → X.KFormL → X.JIsoL (cvOf3 A3 P0 ψ0 P1 ψ1) → X.RatZ →
    (∀ j t, (A3.A.fam.L j t).OkH ∧ (A3.liftI j t).InertRationalAdjoint) → HeckeIntertwiningLifts A3 X hW → LiftActionUnitary X gW →
    LiftGroupEquivariance A3 X gW → LevelTypeOfLifts A3 X (P1 := P1) (ψ1 := ψ1) (Dc := Dc) (Sp := Sp) (Zsc := Zsc) gW false P0 ψ0 →
    X.PartsW false → OntoC A3 X P0 ψ0 P1 ψ1 hW →
    LiftsEig3 A3 X P0 ψ0 (eigensystemChoice A3 X P0 ψ0 P1 ψ1 hW) ∧ LiftsTyp3 A3 (eigensystemChoice A3 X P0 ψ0 P1 ψ1 hW)
def UnitaryTwoPackageStatement : Prop :=
  ∀ (A3 : FamIn3 K G Pl0 I0 Ty T m) (X : CxData A3.fam3.amb3) (s : ℕ) (P0 : Subgroup G) (ψ0 : P0 →* Kˣ)
    (P1 : Subgroup G) (ψ1 : P1 →* Kˣ) (Dc : ∀ Zs : DefSub A3.fam3.amb3, DefCols (A3.side3 P1 ψ1 Zs))
    (Sp : ∀ Zs : DefSub A3.fam3.amb3, SPer (Dc Zs)) (Zsc : DefSub A3.fam3.amb3 → IndefScale A3.fam3.base3)
    (hW : ∀ j t, (A3.liftI j t).OpIx → Module.End ℂ (X.W j)) (gW : ∀ j, Representation ℂ G (X.W j)),
    A3.fam3.Ok3 s → X.KFormR → X.KFormL → X.JIsoR (cvOf3 A3 P0 ψ0 P1 ψ1) → X.JIsoL (cvOf3 A3 P0 ψ0 P1 ψ1) →
    Formalism.IndefR.Rat.RowTest X → Formalism.IndefR.Rat.LiftTest X →
    (∀ j t, (A3.A.fam.L j t).OkH ∧ (A3.liftI j t).InertRationalAdjoint) → HeckeIntertwiningLifts A3 X hW → LiftActionUnitary X gW →
    LiftGroupEquivariance A3 X gW → LevelTypeOfLifts A3 X (P1 := P1) (ψ1 := ψ1) (Dc := Dc) (Sp := Sp) (Zsc := Zsc) gW false P0 ψ0 →
    X.PartsW false → OntoC A3 X P0 ψ0 P1 ψ1 hW →
    LiftsEig3 A3 X P0 ψ0 (eigensystemChoice A3 X P0 ψ0 P1 ψ1 hW) ∧ LiftsTyp3 A3 (eigensystemChoice A3 X P0 ψ0 P1 ψ1 hW)
end Formalism.IndefR.U2



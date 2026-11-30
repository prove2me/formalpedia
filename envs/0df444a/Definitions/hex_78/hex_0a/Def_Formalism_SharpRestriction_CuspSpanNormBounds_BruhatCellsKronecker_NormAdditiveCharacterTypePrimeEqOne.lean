-- Prove2me | Definitions.hex_78.hex_0a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_NormAdditiveCharacterTypePrimeEqOne
-- name    : Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_NormAdditiveCharacterTypePrimeEqOne
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-28T11:56:00.460322+00:00
-- url     : https://prove2.me/theorems/780ac505-f237-5bb5-84ac-3701dff4ac8b
-- title:
--   Norm Additive Character Type Prime Eq One
-- statement:
--   Definitions and structural lemmas for Norm Additive Character Type Prime Eq One, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BruhatCellsKronecker/NormAdditiveCharacterTypePrimeEqOne.lean

import Definitions.hex_23.hex_e6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_OwnEvIntro
import Definitions.hex_c5.hex_d3.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_ProductLValuesPolynomialBound
import Definitions.hex_ff.hex_4d.Def_Formalism_SharpRestriction_CuspSpanNormBounds_NonGenericAndKTwoTheorems
import Definitions.hex_51.hex_34.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LocalBesselAndTopKernel
import Definitions.hex_e3.hex_3a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_AuxiliaryNormPrimes
import Definitions.hex_16.hex_cc.Def_Formalism_SharpRestriction_CuspSpanNormBounds_AdmissibleBoundsFromSource
import Definitions.hex_28.hex_18.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LocalModelPeriodLattices
import Definitions.hex_82.hex_fc.Def_Formalism_FlagUnipotentLattices_SignaturePreservingEntryNorms
import Definitions.hex_61.hex_85.Def_Formalism_FlagUnipotentLattices_ValuationProductBound
import Theorems.hex_cb.hex_8b.Thm_Formalism_HermitianLatticeCounting_Final_S4_assemblyNG
import Theorems.hex_6c.hex_47.Thm_Formalism_HermitianLatticeCounting_Final_S4_assemblyNG2
import Theorems.hex_db.hex_be.Thm_Formalism_HermitianLatticeCounting_P_S4aux_Part2_assemblyNG2
import Theorems.hex_15.hex_42.Thm_Formalism_REAL_sumSq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.MainNotions.BridgeLemma
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S
attribute [local instance] Formalism.BasicNotions.Host.cmStar
section Schur
def htF {k : ℕ} (x : Fin k → ℝ) : ℝ := ∑ a : Fin k, -((a : ℕ) : ℝ) * x a
end Schur
section Mass
variable {eps : ℝ} (Fm : FamP eps)
end Mass
section NG
open Formalism.MainNotions.S.Loc Formalism.MainNotions.S.LocNG ValuativeRel
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
variable {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E] [MeasurableSpace E]
variable {M : Model F E} {V : Type} [AddCommGroup V] [Module E V]
variable {H : HermSp M V} {r : ℕ}
end NG
section K2
open Formalism.MainNotions.S.Cnt
variable {eps : ℝ} (Fm : FamP eps)
def TheoremK2PairBound (D : D7) (u : D.what₂.Word) : Prop :=
  Summable (fun p : pairsIn D.s (NonGenericAndKTwoTheorems.TermsPP D u u) => ‖D.s.pval p.1‖) ∧
    (∏ i : Fin 2, (1 + 3 / (D.host.g i : ℝ))) ^ D.R.f * gaG D *
        (∑' p : pairsIn D.s (NonGenericAndKTwoTheorems.TermsPP D u u), D.s.pval p.1).re ≤
      (D.duS u : ℝ) * Real.exp (-((D.R.k : ℝ) * D.R.f * Real.log D.R.k))
def RelevantZeroTermsVanish (D : D7) : Prop :=
  ∀ u u' : D.what₂.Word, u ≠ u' → ∀ t : D.s.Term u u', D.s.relevant t → D.s.Gterm t = 0 → D.s.aTerm u u' t = 0
end K2
section Copies
end Copies
section Vol
def gvTriv (D : D7) : Cnt.GaugeVol D := ⟨fun _ => 0, fun _ => 0, fun _ _ _ _ _ => rfl⟩
variable {eps : ℝ} (Fm : FamP eps)
end Vol
section NGEq
open Formalism.MainNotions.S.Loc Formalism.MainNotions.S.LocNG ValuativeRel ComplexConjugate
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
variable {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E] [MeasurableSpace E]
variable {M : Model F E} {V : Type} [AddCommGroup V] [Module E V]
variable {H : HermSp M V} {r : ℕ} {P : FPair H r}
def NGEqStep (P : FPair H r) (R : Reps P) : Prop :=
  ∀ d : Datum P, (R.RT d).Subsingleton ∧ ∀ t ∈ R.RT d, mu P t = 1 ∧ ¬ BBne (H := H) t
def NGIneq (k : ℕ) (P : FPair H r) (C : ℝ) : Prop :=
  ∀ (R : Reps P) (d0 : Datum P),
    sumSq R d0 (BBne (H := H)) ≤ ENNReal.ofReal (P.Hp ^ (C * ((r : ℝ) + 1) ^ 2) *
        (qF F : ℝ) ^ (-((k : ℝ) - 2 * r - 5))) * nn R d0 ∧
    sumSq R d0 (fun t => ¬ BBne (H := H) t) ≤ ENNReal.ofReal (P.Hp ^ (C * ((r : ℝ) + 1) ^ 2)) * nn R d0 ∧
    sumSq R d0 (fun _ => True) ≤ ENNReal.ofReal (P.Hp ^ (C * ((r : ℝ) + 1) ^ 2)) * nn R d0
end NGEq
section BB
open Formalism.MainNotions.S.Loc Formalism.MainNotions.S.LocNG ValuativeRel
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
variable {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E] [MeasurableSpace E]
variable {M : Model F E} {V : Type} [AddCommGroup V] [Module E V]
variable {H : HermSp M V} {r : ℕ}
end BB
section Frames
open Formalism.MainNotions.S.Loc Formalism.MainNotions.S.LocNG ValuativeRel
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
variable {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E] [MeasurableSpace E]
variable {M : Model F E} {V : Type} [AddCommGroup V] [Module E V]
variable {H : HermSp M V} {r : ℕ}
variable (Fr : FrameD H r)
variable {Fr} {L : Submodule M.L.O (H.Wb Fr.f)}
end Frames
section GramInv
open Formalism.MainNotions.S.Loc Formalism.MainNotions.S.LocNG ValuativeRel
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
variable {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E] [MeasurableSpace E]
variable {M : Model F E} {V : Type} [AddCommGroup V] [Module E V]
variable {H : HermSp M V} {r : ℕ}
variable (Fr : FrameD H r)
variable {P : FPair H r}
def NGEqStep' (P : FPair H r) (R : Reps P) : Prop :=
  ∀ d : Datum P, (R.RT d).Subsingleton ∧ ∀ t ∈ R.RT d, mu P t = 1
end GramInv
section NGAsm
open Formalism.MainNotions.S.Loc Formalism.MainNotions.S.LocNG ValuativeRel
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
variable {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E] [MeasurableSpace E]
variable {M : Model F E} {V : Type} [AddCommGroup V] [Module E V]
variable {H : HermSp M V} {r : ℕ} {P : FPair H r}
def massS (R : Reps P) (d : Datum P) (S : Term V M r → Prop) : ℝ :=
  ∑' t : {t // t ∈ R.RT d ∧ S t}, mu P t.1
structure NGSteps2 (k : ℕ) (R : Reps P) (d0 : Datum P) (c : ℕ) (S : Term V M r → Prop) where
  Ds : Finset R.RD
  off : ∀ d : R.RD, d ∉ Ds → R.RT d.1 = ∅
  summ : ∀ d : R.RD, Summable (fun t : R.RT d.1 => mu P t.1)
  om1 : ∀ t : Term V M r, ‖om P t‖ = 1
  Ty : Type
  fin : Fintype Ty
  typ : Term V M r → Ty
  be : Ty → ℝ
  I : Ty → ℝ
  H1 : 1 ≤ P.Hp
  card : (Fintype.card Ty : ℝ) ≤ P.Hp ^ (c * (r + 1) ^ 2)
  be1 : ∀ τ, 1 ≤ be τ
  I0 : ∀ τ, 0 ≤ I τ
  Ibe : ∀ τ, I τ ≤ be τ
  c2 : ∀ (τ : Ty) (d : Ds), massS R d.1.1 (fun t => S t ∧ typ t = τ) ≤ P.Hp ^ (c * (r + 1) ^ 2) * I τ ^ (k - 1)
  c1 : ∀ τ : Ty, ∑ d : Ds, Datum.wt d0 d.1.1 * massS R d.1.1 (fun t => S t ∧ typ t = τ) ≤
    P.Hp ^ (c * (r + 1) ^ 2) * (be τ ^ (k - 1))⁻¹ * ∑ d : Ds, Datum.wt d0 d.1.1 * ∑' t : R.RT d.1.1, mu P t.1
def nongenericConstantNoGain (c : ℕ) : ℕ := (Formalism.HermitianLatticeCounting.Final.S4.assemblyNG2 c).choose
def gainBoundConstant (c : ℕ) (C₀ : ℝ) : ℕ := (Formalism.HermitianLatticeCounting.Final.S4.assemblyNG c C₀).choose
structure NGSteps1 (k : ℕ) (R : Reps P) (d0 : Datum P) (c : ℕ) (C₀ : ℝ) extends
    NGSteps2 k R d0 c (BBne (H := H)) where
  hk : 4 * r + 7 ≤ k
  q2 : 2 ≤ qF F
  qH : (∃ d : R.RD, ∃ t ∈ R.RT d.1, BBne (H := H) t) → (qF F : ℝ) ≤ P.Hp
  isBe : Ty → Prop
  Ial : ∀ τ, ¬ isBe τ → I τ ≤ be τ / (qF F : ℝ)
  e : ∀ (τ : Ty) (d : Ds), isBe τ → ‖amp R d.1.1 (fun t => BBne (H := H) t ∧ typ t = τ)‖ ≤
    C₀ * (qF F : ℝ) ^ (1 - ((k : ℤ) - 2 * r - 3)) * massS R d.1.1 (fun t => BBne (H := H) t ∧ typ t = τ)
end NGAsm
section NGAll
open Formalism.MainNotions.S.Loc Formalism.MainNotions.S.LocNG ValuativeRel
section One
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
variable {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E] [MeasurableSpace E]
variable {M : Model F E} {V : Type} [AddCommGroup V] [Module E V]
variable {H : HermSp M V} {r : ℕ} {P : FPair H r}
end One
def NGStepsAll (k r c : ℕ) (C₀ : ℝ) : Prop :=
  ∀ (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F]
    (E : Type) [CommRing E] [Algebra F E] [TopologicalSpace E] [MeasurableSpace E]
    (M : Loc.Model F E), M.OK →
    ∀ (V : Type) [AddCommGroup V] [Module E V] (H : Loc.HermSp M V),
      Module.finrank E V = k + 2 * r + 1 →
      ∀ P : LocNG.FPair H r, P.RelG (LocNG.theta M) →
        (∀ (R : Reps P) (d : Datum P), R.RT d = ∅) ∨
        (1 ≤ P.Hp ∧
          (∀ (R : Reps P) (d0 : Datum P), Nonempty (NGSteps1 k R d0 c C₀) ∧
            Nonempty (NGSteps2 k R d0 c (fun t => ¬ BBne (H := H) t)) ∧ Nonempty (NGSteps2 k R d0 c (fun _ => True))) ∧
          (P.PrimeTo → ∀ R : Reps P, NGEqStep' P R))
end NGAll
end Formalism.MainNotions.BridgeLemma
end



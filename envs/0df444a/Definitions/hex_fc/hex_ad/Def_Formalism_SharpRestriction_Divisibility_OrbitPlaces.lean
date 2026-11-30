-- Prove2me | Definitions.hex_fc.hex_ad.Def_Formalism_SharpRestriction_Divisibility_OrbitPlaces
-- name    : Formalism_SharpRestriction_Divisibility_OrbitPlaces
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-28T07:55:39.486569+00:00
-- url     : https://prove2.me/theorems/fcad9431-50b2-4ec6-9dd1-808de48298f4
-- title:
--   Orbit Places
-- statement:
--   Definitions and structural lemmas for Orbit Places, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/OrbitPlaces.lean

import Definitions.hex_ec.hex_89.Def_Formalism_SharpRestriction_GrowthBounds_WeilJacquetShalikaLaw
import Definitions.hex_ac.hex_e7.Def_Formalism_SharpRestriction_Divisibility_ProductZerothFirstParts
import Definitions.hex_b1.hex_d7.Def_Formalism_LocalRingCardinality_DataKerI
import Definitions.hex_f2.hex_96.Def_Development_AutomorphicArithmetic_OrbitLabellings_ColDefs
import Theorems.hex_45.hex_34.Thm_Formalism_BasicNotions_nuD_rows
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Classical
open NumberField IsDedekindDomain Formalism.FrobeniusOrbits Formalism.BasicNotions Formalism.BasicNotions.DV Formalism.MainNotions.G Formalism.MainNotions.WeilJacquetShalikaLaw
namespace Formalism.MainNotions.OrbitPlaces
instance instFactRes (D : D7) (w : D.what₂.places.Pl) : Fact (D.what₂.places.resChar w).Prime :=
  ⟨D.what₂.places.resChar_prime w⟩
abbrev Pl (D : D7) : Type := Bool × HH D
def KGe0 (D : D7) (u : D.what₂.Word) (w : D.what₂.places.Pl) (i : ℕ) (s : ℝ) : Prop :=
  ∀ x ∈ ((D.fm u).lat i).L, ∃ y, (D.fm u).emb (i + 1) y = (D.mem u).C.K i ((D.fm u).emb i x) ∧
    VGe D w ((D.fm u).lat (i + 1)).L y s
def KGeTw {D : D7} (T : TwForms D) (u : D.what₂.Word) (μ : D.what₂.Tup) (w : D.what₂.places.Pl) (i : ℕ) (s : ℝ) : Prop :=
  ∀ x ∈ ((T.fm u μ).lat i).L, ∃ y, (T.fm u μ).emb (i + 1) y = (D.chTw u μ).K i ((T.fm u μ).emb i x) ∧
    VGe D w ((T.fm u μ).lat (i + 1)).L y s
def KGe {D : D7} (T : TwForms D) (u : D.what₂.Word) (μ : D.what₂.Tup) (w : D.what₂.places.Pl) (i : ℕ) (s : ℝ) : Prop :=
  (μ = D.what₂.mu0 → KGe0 D u w i s) ∧ (μ ≠ D.what₂.mu0 → KGeTw T u μ w i s)
def ValuationComposition (D : D7) (T : TwForms D) : Prop :=
  ∀ u μ (w : D.what₂.places.Pl) (s : ℕ → ℝ), (∀ i < D.R.m, KGe T u μ w i (s (i + 1))) →
    ∀ x ∈ (D.fm u).S 0 w, ColGe T u μ w x (∑ j ∈ SizeData₂.lifts D, s j)
structure Ent (D : D7) where

  nu : D.what₂.Word → ℕ → Pl D → YoungDiagram

  nu_row : ∀ u i, i < D.R.m → ∀ z r, (((nu u i z).rowLen r : ℕ) : ℝ) =
    if r < D.R.N i then DV.nuRow D u (i + 1) (tauPl D z) r else 0

  nu_rows : ∀ u i z, (nu u i z).colLen 0 ≤ D.R.N i

  Th : ∀ u μ (w : D.what₂.places.Pl) (i : ℕ), (D.chTw u μ).cls i → (D.chTw u μ).cls (i + 1) →
    MvPowerSeries (Pl D × Fin (D.R.N i) × Fin (D.R.N (i + 1))) ℂ_[D.what₂.places.resChar w]

  ep : ∀ w : D.what₂.places.Pl, ℂ_[D.what₂.places.resChar w]

  be : ∀ w : D.what₂.places.Pl, Pl D → MvPowerSeries (ZMod (nP D (D.what₂.places.resChar w))) ℂ_[D.what₂.places.resChar w]

  sg : ∀ w : D.what₂.places.Pl, Pl D → ℂ_[D.what₂.places.resChar w]
variable {D : D7}
def Ent.size (E : Ent D) (u : D.what₂.Word) (i : ℕ) (z : Pl D) : ℝ := ((E.nu u i z).cells.card : ℝ)
def Ent.row (E : Ent D) (u : D.what₂.Word) (i : ℕ) (z : Pl D) (r : ℕ) : ℝ := ((E.nu u i z).rowLen r : ℝ)
def Ent.cap (E : Ent D) (u : D.what₂.Word) (i : ℕ) (z : Pl D) : ℝ := if IsTopPl D z then E.row u i z 1 else E.row u i z 0
def EntGe (E : Ent D) (u : D.what₂.Word) (μ : D.what₂.Tup) (w : D.what₂.places.Pl) (i : ℕ) (B : ℝ) : Prop :=
  ∀ (L : (D.chTw u μ).cls i) (L' : (D.chTw u μ).cls (i + 1)),
    product_zeroth_first_parts.KvalGe (D.R.N i) (D.R.N (i + 1)) (D.what₂.places.resChar w) (E.nu u i) (E.Th u μ w i L L') B
def LevelFree (Dx : DivX D) (u : D.what₂.Word) (μ : D.what₂.Tup) (w : D.what₂.places.Pl) : Prop :=
  D.what₂.places.resChar w ≠ (D.mem u).A.T ∧ D.what₂.places.resChar w ∉ ({D.host.g 0, D.host.g 1} : Finset ℕ) ∧
    D.what₂.places.resChar w ∉ Dx.Qp μ
def KForm (E : Ent D) (Dx : DivX D) (T : TwForms D) (sp : ℝ) : Prop :=
  DGamDef D → ∀ u μ (w : D.what₂.places.Pl), DV.Used D μ → LevelFree Dx u μ w → ∀ i < D.R.m, ∀ B : ℝ, EntGe E u μ w i B →
    KGe T u μ w i (B - (if i = 0 then 1 - sp else 1) * vDG D u w)
section Layer
variable {u : D.what₂.Word} {C : ColumnChain D.R D.what₂.Tau (D.hcW u)} {A : ColumnsAtT D.R C} {P : PeriodMap D.R C}
  (M : MemberForms D.what₂.LL D.what₂.embLL D.what₂.places D.what₂.Tau (D.hcW u) C A P) (w : D.what₂.places.Pl)
def KG (i : ℕ) (s : ℝ) : Prop :=
  ∀ x ∈ (M.lat i).L, ∃ y, M.emb (i + 1) y = C.K i (M.emb i x) ∧ VGe D w (M.lat (i + 1)).L y s
structure ValLat where
  val : ∀ i, C.cls i → AddSubgroup (C.Y i → ℂ)
  val_smul : ∀ i c (r : D.what₂.LL), r ∈ intW D.what₂.places w → ∀ f ∈ val i c, D.what₂.embLL r • f ∈ val i c
  lat_iff : ∀ i, i ≤ D.R.m → ∀ φ : C.cls i → C.Y i → ℂ,
    (∃ x ∈ locW D.what₂.places w (M.lat i).L, M.emb i x = φ) ↔ (φ ∈ M.Fi i ∧ ∀ c, φ c ∈ val i c)
variable {M w}
def PairGe (V : ValLat M w) (i : ℕ) (s : ℝ) : Prop :=
  ∃ a : D.what₂.LL, (a = 0 ∨ ur D w s ≤ (vAdd (D.plEq w) a : ℝ)) ∧
    ∀ (c : C.cls i) (c' : C.cls (i + 1)), ∀ f ∈ V.val i c, ∃ g ∈ V.val (i + 1) c', C.Kmap i c c' f = D.what₂.embLL a • g
end Layer
structure Vals (D : D7) (Dx : DivX D) (T : TwForms D) where
  v0 : ∀ u (w : D.what₂.places.Pl), LevelFree Dx u D.what₂.mu0 w → ValLat (D.fm u) w
  vT : ∀ u μ (w : D.what₂.places.Pl), LevelFree Dx u μ w → ValLat (T.fm u μ) w
def EntPair (E : Ent D) (Dx : DivX D) (T : TwForms D) (V : Vals D Dx T) : Prop :=
  (∀ u (w : D.what₂.places.Pl) (hL : LevelFree Dx u D.what₂.mu0 w), ∀ i < D.R.m, ∀ B : ℝ, EntGe E u D.what₂.mu0 w i B →
    PairGe (V.v0 u w hL) i B) ∧
  ∀ u μ, DV.Used D μ → μ ≠ D.what₂.mu0 → ∀ (w : D.what₂.places.Pl) (hL : LevelFree Dx u μ w), ∀ i < D.R.m, ∀ B : ℝ, EntGe E u μ w i B →
    PairGe (V.vT u μ w hL) i B
def KFi (D : D7) (T : TwForms D) : Prop :=
  (∀ u, ∀ i < D.R.m, ∀ φ ∈ (D.fm u).Fi i, (D.mem u).C.K i φ ∈ (D.fm u).Fi (i + 1)) ∧
    ∀ u μ, DV.Used D μ → ∀ i < D.R.m, ∀ φ ∈ (T.fm u μ).Fi i, (D.chTw u μ).K i φ ∈ (T.fm u μ).Fi (i + 1)
def Stab0 (D : D7) : Prop :=
  (∀ u c, Nat.card ((D.mem u).C.stab 0 c) = 1) ∧ ∀ u μ, DV.Used D μ → ∀ c, Nat.card ((D.chTw u μ).stab 0 c) = 1
def SupSpansPsiPart (D : D7) (sp : ℝ) : Prop := sp = 0 ∨ (sp = 1 ∧ Stab0 D)
def ConclusionW (D : D7) : Prop :=
  ∀ (l : ℕ) [Fact l.Prime] (N0 N1 : ℕ) (nu : Pl D → YoungDiagram) (Th : MvPowerSeries (Pl D × Fin N0 × Fin N1) ℂ_[l]) (B : ℝ),
    product_zeroth_first_parts.KvalGe N0 N1 l nu Th B ↔ product_zeroth_first_parts.ExpansionCoeffValuationGe N0 N1 l nu Th B
def WeightsFromStandardBasis (D : D7) : Prop := product_zeroth_first_parts.MinorProdSpanHasCompl → ConclusionW D
def orbMap (D : D7) (p : ℕ) (z : Pl D) (s : ZMod (nP D p)) : Pl D := posPl D p z s.val
def backPl (D : D7) (p : ℕ) (z : Pl D) (e : ℕ) : Pl D := posPl D p z (e * (nP D p - 1))
def IsReps (D : D7) (p : ℕ) (R : Finset (Pl D)) : Prop := ∀ z, ∃! r, r ∈ R ∧ ∃ e : ℕ, posPl D p r e = z
structure OrbOK (D : D7) (p : ℕ) : Prop where
  five : 5 ≤ p
  even : Even (nP D p)
  two : 2 ≤ nP D p
def logPl (D : D7) (p : ℕ) [Fact p.Prime] {β : Type} (v : Pl D × β) : MvPowerSeries (Pl D × β) ℂ_[p] :=
  fun m => ∑ e ∈ Finset.range (JetTdeg m + 1),
    if m = Finsupp.single (backPl D p v.1 (2 * e), v.2) ((p ^ 2) ^ e) then (((p : ℂ_[p]) ^ e)⁻¹) else 0
def restr (D : D7) (p : ℕ) [Fact p.Prime] {N0 N1 : ℕ} (z : Pl D) (Th : MvPowerSeries (Pl D × Fin N0 × Fin N1) ℂ_[p]) :
    MvPowerSeries (ZMod (nP D p) × Fin N0 × Fin N1) ℂ_[p] :=
  fun m => MvPowerSeries.coeff (m.mapDomain fun v => (orbMap D p z v.1, v.2)) Th
def restr1 (D : D7) (p : ℕ) [Fact p.Prime] {N0 N1 : ℕ} (z : Pl D) (Th : MvPowerSeries (Pl D × Fin N0 × Fin N1) ℂ_[p]) :
    MvPowerSeries (ZMod 1 × Fin N0 × Fin N1) ℂ_[p] :=
  fun m => MvPowerSeries.coeff (m.mapDomain fun v => (z, v.2)) Th
def orbLoc (E : Ent D) (p : ℕ) [Fact p.Prime] (h : OrbOK D p) (u : D.what₂.Word) (i : ℕ) (z : Pl D)
    (Th : MvPowerSeries (ZMod (nP D p) × Fin (D.R.N i) × Fin (D.R.N (i + 1))) ℂ_[p]) : product_zeroth_first_parts.Loc where
  J := { l := p, five_le_l := h.five, d := nP D p, d_even := h.even, two_le_d := h.two, N0 := D.R.N i, N1 := D.R.N (i + 1),
         Th := Th }
  rank_lt_alt := product_zeroth_first_parts.N_pred_lt D.R (i + 1) (Nat.le_add_left 1 i)
  nu := fun s => E.nu u i (orbMap D p z s)
  nu_rows := fun s => E.nu_rows u i (orbMap D p z s)
  TT := Finset.univ.filter fun s : ZMod (nP D p) => IsTopPl D (orbMap D p z s)
def oneLoc (E : Ent D) (p : ℕ) [Fact p.Prime] (h5 : 5 ≤ p) (u : D.what₂.Word) (i : ℕ) (z : Pl D)
    (Th : MvPowerSeries (ZMod 1 × Fin (D.R.N i) × Fin (D.R.N (i + 1))) ℂ_[p]) : product_zeroth_first_parts.Loc1 where
  J := { l := p, five_le_l := h5, N0 := D.R.N i, N1 := D.R.N (i + 1), Th := Th }
  rank_lt_alt := product_zeroth_first_parts.N_pred_lt D.R (i + 1) (Nat.le_add_left 1 i)
  nu := E.nu u i z
  nu_rows := E.nu_rows u i z
def OrbitThetaExpansion (Lc : product_zeroth_first_parts.Loc) (ep sg : ℂ_[Lc.l]) (be : MvPowerSeries (ZMod Lc.d) ℂ_[Lc.l]) : Prop :=
  ∃ U : MvPowerSeries (ZMod Lc.d × Fin Lc.N0 × Fin Lc.N1) ℂ_[Lc.l], (∀ m, ‖MvPowerSeries.coeff m U‖ ≤ 1) ∧
    Lc.Tht ep = U * MvPowerSeries.subst (jetLogG Lc.l Lc.d (β := Fin Lc.N0 × Fin Lc.N1))
      (product_zeroth_first_parts.expS ℂ_[Lc.l] (sg • Lc.beSum be))
def OrbGe (E : Ent D) (p : ℕ) [Fact p.Prime] (h : OrbOK D p) (u : D.what₂.Word) (i : ℕ) (z : Pl D) (ep sg : ℂ_[p])
    (be : MvPowerSeries (ZMod (nP D p)) ℂ_[p]) (β : ℝ) : Prop :=
  ∀ Th, OrbitThetaExpansion (orbLoc E p h u i z Th) ep sg be →
    product_zeroth_first_parts.KvalGe (D.R.N i) (D.R.N (i + 1)) p (fun s => E.nu u i (orbMap D p z s)) Th β
def OneGe (E : Ent D) (p : ℕ) [Fact p.Prime] (h5 : 5 ≤ p) (u : D.what₂.Word) (i : ℕ) (z : Pl D) (β : ℝ) : Prop :=
  ∀ Th, (oneLoc E p h5 u i z Th).AdmB →
    product_zeroth_first_parts.KvalGe (D.R.N i) (D.R.N (i + 1)) p (fun _ : ZMod 1 => E.nu u i z) Th β
def beAll (D : D7) (p : ℕ) [Fact p.Prime] {N0 N1 : ℕ} (R : Finset (Pl D)) (sg : Pl D → ℂ_[p])
    (be : Pl D → MvPowerSeries (ZMod (nP D p)) ℂ_[p]) : MvPowerSeries (Pl D × Fin N0 × Fin N1) ℂ_[p] :=
  ∑ r ∈ R, sg r • ∑ a : Fin N0, ∑ b : Fin N1,
    MvPowerSeries.subst (fun s : ZMod (nP D p) =>
      (MvPowerSeries.X (orbMap D p r s, a, b) : MvPowerSeries (Pl D × Fin N0 × Fin N1) ℂ_[p])) (be r)
def BeOK (D : D7) (p : ℕ) [Fact p.Prime] (R : Finset (Pl D)) (ep : ℂ_[p]) (sg : Pl D → ℂ_[p])
    (be : Pl D → MvPowerSeries (ZMod (nP D p)) ℂ_[p]) : Prop :=
  ‖ep‖ = 1 ∧ (∀ r ∈ R, sg r = 1 ∨ sg r = -1) ∧
    ∀ r ∈ R, product_zeroth_first_parts.B1 p (nP D p) (be r) ∧ product_zeroth_first_parts.B2 p (nP D p) (be r) ∧ product_zeroth_first_parts.B3 p (nP D p) (be r) ∧ product_zeroth_first_parts.B4 p (nP D p) (be r)
def ThetaExpansionAllPlaces (D : D7) (p : ℕ) [Fact p.Prime] {N0 N1 : ℕ} (R : Finset (Pl D)) (ep : ℂ_[p]) (sg : Pl D → ℂ_[p])
    (be : Pl D → MvPowerSeries (ZMod (nP D p)) ℂ_[p]) (Th : MvPowerSeries (Pl D × Fin N0 × Fin N1) ℂ_[p]) : Prop :=
  ∃ U : MvPowerSeries (Pl D × Fin N0 × Fin N1) ℂ_[p], (∀ m, ‖MvPowerSeries.coeff m U‖ ≤ 1) ∧
    MvPowerSeries.subst (fun v : Pl D × Fin N0 × Fin N1 => MvPowerSeries.C ep * logPl D p v) Th =
      U * MvPowerSeries.subst (logPl D p (β := Fin N0 × Fin N1)) (product_zeroth_first_parts.expS ℂ_[p] (beAll D p R sg be))
def ThetaExpansionRealPlaces (D : D7) (p : ℕ) [Fact p.Prime] {N0 N1 : ℕ} (Th : MvPowerSeries (Pl D × Fin N0 × Fin N1) ℂ_[p]) : Prop :=
  ∃ ep0 : ℂ_[p], ‖ep0‖ = 1 ∧ ∃ be : Pl D → MvPowerSeries (ZMod 2) ℂ_[p],
    (∀ z, product_zeroth_first_parts.B1 p 2 (be z) ∧ product_zeroth_first_parts.B2 p 2 (be z) ∧ product_zeroth_first_parts.B3 p 2 (be z) ∧ product_zeroth_first_parts.B4 p 2 (be z)) ∧
    ∃ ep : Pl D → ℂ_[p], (∀ z, ‖ep z‖ = 1) ∧ ∃ sg : Pl D → ℂ_[p], (∀ z, sg z = 1 ∨ sg z = -1) ∧
    ∃ U : MvPowerSeries (Pl D × Fin N0 × Fin N1) ℂ_[p], (∀ m, ‖MvPowerSeries.coeff m U‖ ≤ 1) ∧
      MvPowerSeries.subst (fun v : Pl D × Fin N0 × Fin N1 => MvPowerSeries.C ep0 * logPl D p v) Th =
        U * MvPowerSeries.subst (logPl D p (β := Fin N0 × Fin N1))
          (product_zeroth_first_parts.expS ℂ_[p] (∑ z : Pl D, (sg z / 2) • ∑ a : Fin N0, ∑ b : Fin N1,
            MvPowerSeries.subst (fun s : ZMod 2 => if s = 0 then
                (MvPowerSeries.X (z, a, b) : MvPowerSeries (Pl D × Fin N0 × Fin N1) ℂ_[p])
              else MvPowerSeries.C (ep z) * MvPowerSeries.X (z, a, b)) (be z)))
def EvenConditionsAllReal (D : D7) (p : ℕ) [Fact p.Prime] {N0 N1 : ℕ} (Th : MvPowerSeries (Pl D × Fin N0 × Fin N1) ℂ_[p]) : Prop :=
  UpperTheory.G2.HasThetaProductForm p (nP D p) (posPl D p) Th
def OrbitsAddLowerBound (E : Ent D) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (h : OrbOK D p) (u : D.what₂.Word) (i : ℕ), i < D.R.m → ∀ R : Finset (Pl D), IsReps D p R →
    ∀ (ep : ℂ_[p]) (sg : Pl D → ℂ_[p]) (be : Pl D → MvPowerSeries (ZMod (nP D p)) ℂ_[p]), BeOK D p R ep sg be →
    ∀ β : Pl D → ℝ, (∀ r ∈ R, OrbGe E p h u i r ep (sg r) (be r) (β r)) →
    ∀ Th, ThetaExpansionAllPlaces D p R ep sg be Th → product_zeroth_first_parts.KvalGe (D.R.N i) (D.R.N (i + 1)) p (E.nu u i) Th (∑ r ∈ R, β r)
def OrbitsAddAtConjugate (E : Ent D) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (h5 : 5 ≤ p), nP D p = 1 → ∀ (u : D.what₂.Word) (i : ℕ), i < D.R.m →
    ∀ β : Pl D → ℝ, (∀ z, OneGe E p h5 u i z (β z)) →
    ∀ Th, ThetaExpansionRealPlaces D p Th → product_zeroth_first_parts.KvalGe (D.R.N i) (D.R.N (i + 1)) p (E.nu u i) Th (∑ z, β z)
def OrbitRestriction (E : Ent D) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (h : OrbOK D p) (u : D.what₂.Word) (i : ℕ) (R : Finset (Pl D)), IsReps D p R →
    ∀ (ep : ℂ_[p]) (sg : Pl D → ℂ_[p]) (be : Pl D → MvPowerSeries (ZMod (nP D p)) ℂ_[p]), BeOK D p R ep sg be →
    ∀ Th, ThetaExpansionAllPlaces D p R ep sg be Th → ∀ r ∈ R, OrbitThetaExpansion (orbLoc E p h u i r (restr D p r Th)) ep (sg r) (be r)
def OrbitRestrictionAtConjugate (E : Ent D) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (h5 : 5 ≤ p), nP D p = 1 → ∀ (u : D.what₂.Word) (i : ℕ),
    ∀ Th, ThetaExpansionRealPlaces D p Th → ∀ z, (oneLoc E p h5 u i z (restr1 D p z Th)).AdmB
variable {L : SizeData₂ D}
def repsPl (X : Inst D L) (p : ℕ) : Finset (Pl D) :=
  if IsSg D p then (reps X p).image (fun t => ((false, t) : Pl D))
  else (reps X p).image (fun t => ((false, t) : Pl D)) ∪ (reps X p).image (fun t => ((true, t) : Pl D))
def topsOrb (D : D7) (p : ℕ) (r : Pl D) : ℕ :=
  (Finset.univ.filter fun s : ZMod (nP D p) => IsTopPl D (orbMap D p r s)).card
def g0Pl (X : Inst D L) (K : Consts) (p j : ℕ) (r : Pl D) : ℝ :=
  if r.1 = false then max (g0 X K (aL L) (bL L) p j r.2) 0 else 0
def errF (L : SizeData₂ D) (K : Consts) (ce : ErrC) (j p : ℕ) (r : Pl D) : ℝ :=
  gam p * (topsOrb D p r : ℝ) * (L.sc.b + L.etaSz + 1 + 3 * L.Sc) +
    ce.c6 * (∑ s : ZMod (nP D p), wPl D j (orbMap D p r s)) / (p : ℝ) +
    (nP D p : ℝ) * (D.R.N (j - 1) : ℝ) * (D.R.N j : ℝ) * (Real.logb p (4 * (nP D p : ℝ) * Nm D * L.sc.a) + 1) +
    (K.dl1 * (nP D p : ℝ) * Nm D ^ 2 * Real.logb p (2 * L.sc.a) +
      K.dl2 * (topsOrb D p r : ℝ) * Real.logb p (2 * L.sc.a) ^ 2)
def betaI (X : Inst D L) (K : Consts) (ce : ErrC) (j p : ℕ) (r : Pl D) : ℝ :=
  if r ∈ kindA D p then g0Pl X K p j r else g0Pl X K p j r + FOrb D j p r - errF L K ce j p r
structure Shape (D : D7) (L : SizeData₂ D) (X : Inst D L) (E : Ent D) : Prop where

  wpos : ∀ i < D.R.m, ∀ z, 0 < wPl D (i + 1) z

  low : ∀ u, ∀ i < D.R.m, ∀ z, ¬ IsTopPl D z → 0 ≤ E.size u i z - ((D.R.k : ℝ) - 1) * wPl D (i + 1) z ∧
    E.size u i z - ((D.R.k : ℝ) - 1) * wPl D (i + 1) z ≤ 4 * wPl D (i + 1) z

  top : ∀ u, ∀ i < D.R.m, ∀ z, IsTopPl D z →
    0 ≤ E.size u i z - E.row u i z 0 - (((D.R.k : ℝ) - 1) * wPl D (i + 1) z - 2 * wPl D (i + 1) z) ∧
    E.size u i z - E.row u i z 0 - (((D.R.k : ℝ) - 1) * wPl D (i + 1) z - 2 * wPl D (i + 1) z) ≤ 4 * wPl D (i + 1) z

  top1 : ∀ u, ∀ i < D.R.m, ∀ z, IsTopPl D z → 2 * wPl D (i + 1) z ≤ E.row u i z 0

  sizeA : ∀ u, ∀ i < D.R.m, ∀ z, E.size u i z ≤ L.sc.a ^ 2

  rankA : 2 * Real.logb 5 (L.sc.a ^ 2) + 2 ≤ (D.R.k : ℝ) - 1

  xa : L.sc.X'' D.R.n ≤ L.sc.a ∧ 1 < L.sc.a

  capW : ∀ u, ∀ i < D.R.m, ∀ z, E.cap u i z ≤ L.sc.b + L.etaSz + 1 + 3 * L.Sc

  alG : ∀ u, ∀ i < D.R.m, ∀ t ∈ D.host.TT, al L (aL L) t ≤ E.row u i (false, t) 0 - E.row u i (false, t) 1

  capG : ∀ u, ∀ i < D.R.m, ∀ z, E.cap u i z ≤ fillG X (bL L) (i + 1) z + cG L
structure CLarge (C6 Cd : ℝ) (K : Consts) (ce : ErrC) : Prop where

  nonneg : 0 ≤ Cd

  c6 : C6 ≤ ce.c6

  dl1 : 3 * Cd ≤ 1 + K.dl1

  dl1nn : 0 ≤ K.dl1
  dl2 : 0 ≤ K.dl2

  dig : 3 * Cd ≤ ce.dig
def OrbitParityCond (D : D7) : Prop :=
  (∀ p : ℕ, p.Prime → ((IsResidueClassZero D p ∧ HEv D p) ∨ IsSg D p) → OrbOK D p) ∧
    ∀ p : ℕ, p.Prime → IsResidueClassZero D p → 5 ≤ p
def TypePrimeNotDiscriminant (D : D7) : Prop := ∀ i, D.host.g i ≠ D.host.d
def EvenConditionsInert (E : Ent D) (Dx : DivX D) : Prop :=
  ∀ u μ (w : D.what₂.places.Pl), LevelFree Dx u μ w →
    ((IsResidueClassZero D (D.what₂.places.resChar w) ∧ HEv D (D.what₂.places.resChar w)) ∨ IsSg D (D.what₂.places.resChar w)) →
    ∀ R, IsReps D (D.what₂.places.resChar w) R → BeOK D (D.what₂.places.resChar w) R (E.ep w) (E.sg w) (E.be w) ∧
      ∀ i < D.R.m, Even (D.R.N i * D.R.N (i + 1)) → ∀ L L', ThetaExpansionAllPlaces D (D.what₂.places.resChar w) R (E.ep w) (E.sg w) (E.be w) (E.Th u μ w i L L')
def EvenConditionsAtC (E : Ent D) (Dx : DivX D) : Prop :=
  (∀ u μ (w : D.what₂.places.Pl), LevelFree Dx u μ w → IsResidueClassZero D (D.what₂.places.resChar w) →
    hP D (D.what₂.places.resChar w) = 0 → ∀ i < D.R.m, Even (D.R.N i * D.R.N (i + 1)) → ∀ L L', ThetaExpansionRealPlaces D (D.what₂.places.resChar w) (E.Th u μ w i L L')) ∧
  ∀ u μ (w : D.what₂.places.Pl), LevelFree Dx u μ w → IsCs D (D.what₂.places.resChar w) →
    ∀ i < D.R.m, Even (D.R.N i * D.R.N (i + 1)) → ∀ L L', EvenConditionsAllReal D (D.what₂.places.resChar w) (E.Th u μ w i L L')
def Cor2 (Lo : product_zeroth_first_parts.Loc) (C6 Cd : ℝ) : Prop :=
  ∀ a : ℝ, Lo.HidaSetting a →
    ∀ (k : ℕ) (w E : ZMod Lo.d → ℝ), 3 ≤ k → (∀ s, 0 < w s) →
      (∀ s, 0 ≤ E s ∧ E s ≤ 4 * w s) →
      (∀ s, s ∉ Lo.TT → (Lo.Dl s : ℝ) = ((k : ℝ) - 1) * w s + E s) →
      (∀ s, s ∈ Lo.TT → (Lo.Dl s : ℝ) = ((k : ℝ) - 1) * w s - 2 * w s + E s) →
      product_zeroth_first_parts.KvalGe Lo.N0 Lo.N1 Lo.l Lo.nu Lo.Th
        ((∑ s ∈ Lo.TT, Lo.baseTerm s) + lpF Lo.l Lo.d (fun s => ((k : ℝ) - 1) * w s) -
          C6 * (∑ s, w s) / (Lo.l : ℝ) - product_zeroth_first_parts.gam Lo.l * (∑ s ∈ Lo.TT, (Lo.Wc s : ℝ)) -
          Cd * ((Lo.d : ℝ) * Lo.N0 * Lo.N1 * (Real.logb Lo.l a + 1)))
def OrbitLetterBoundsAll (C6 Cd : ℝ) : Prop :=
  (∀ Lo : product_zeroth_first_parts.Loc, Lo.AdmB → Lo.ThmA Cd ∧ Cor2 Lo C6 Cd) ∧ ∀ Lo : product_zeroth_first_parts.Loc1, Lo.AdmB → Lo.ThmOne Cd
def OrbitBoundWithoutOperator (E : Ent D) (X : Inst D L) (K : Consts) : Prop :=
  ∀ (w : D.what₂.places.Pl) (h : OrbOK D (D.what₂.places.resChar w)), IsResidueClassZero D (D.what₂.places.resChar w) →
    hP D (D.what₂.places.resChar w) ≠ 0 → (D.what₂.places.resChar w : ℝ) ≤ L.sc.X'' D.R.n → ∀ u, ∀ i < D.R.m, ∀ t0 ∈ reps X (D.what₂.places.resChar w),
      OrbGe E (D.what₂.places.resChar w) h u i (false, t0) (E.ep w) (E.sg w (false, t0)) (E.be w (false, t0))
        (max (g0 X K (aL L) (bL L) (D.what₂.places.resChar w) (i + 1) t0) 0)
def JetIntegralityBis (E : Ent D) (Dx : DivX D) : Prop :=
  ∀ u μ (w : D.what₂.places.Pl), LevelFree Dx u μ w → D.what₂.places.resChar w ≠ D.host.d → ∀ i < D.R.m,
    Even (D.R.N i * D.R.N (i + 1)) → EntGe E u μ w i 0
def ShapeD (D : D7) (p : ℕ) [Fact p.Prime] {N0 N1 : ℕ} (Th : MvPowerSeries (Pl D × Fin N0 × Fin N1) ℂ_[p]) : Prop :=
  ∃ S : ℂ_[p], ‖S‖ ≤ (p : ℝ) ^ ((1 : ℝ) / 2) ∧ ∃ ut : HH D → ℂ_[p], (∀ t, ‖ut t‖ ≤ 1) ∧
    ∃ sg' : MvPowerSeries (Pl D × Fin N0 × Fin N1) ℂ_[p],
      (∀ m, ‖(m.prod fun _ n => (n.factorial : ℂ_[p])) * MvPowerSeries.coeff m sg'‖ ≤ 1) ∧
      Th = product_zeroth_first_parts.expS ℂ_[p] (-(S • ∑ t : HH D, ut t • ∑ a : Fin N0, ∑ b : Fin N1,
        (MvPowerSeries.X ((false, t), a, b) * MvPowerSeries.X ((true, t), a, b) :
          MvPowerSeries (Pl D × Fin N0 × Fin N1) ℂ_[p]))) * sg'
def ThetaKernelShapeAtD (E : Ent D) (Dx : DivX D) : Prop :=
  ∀ u μ (w : D.what₂.places.Pl), LevelFree Dx u μ w → D.host.cls (D.what₂.places.resChar w) = PrimeClass.ramD →
    ∀ i < D.R.m, ∀ L L', ShapeD D (D.what₂.places.resChar w) (E.Th u μ w i L L')
def OrbitValuationBound (E : Ent D) (X : Inst D L) (K : Consts) (ce : ErrC) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (h : OrbOK D p), ((IsResidueClassZero D p ∧ hP D p ≠ 0) ∨ IsSg D p) → (p : ℝ) ≤ L.sc.X'' D.R.n →
    ∀ u, ∀ i < D.R.m, ∀ r ∈ repsPl X p, r ∈ kindBC D p →
    ∀ (ep sg : ℂ_[p]) (be : MvPowerSeries (ZMod (nP D p)) ℂ_[p]), ‖ep‖ = 1 → (sg = 1 ∨ sg = -1) →
      product_zeroth_first_parts.B1 p (nP D p) be → product_zeroth_first_parts.B2 p (nP D p) be → product_zeroth_first_parts.B3 p (nP D p) be → product_zeroth_first_parts.B4 p (nP D p) be →
      OrbGe E p h u i r ep sg be (g0Pl X K p (i + 1) r + FOrb D (i + 1) p r - errF L K ce (i + 1) p r)
def EntriesAtInert (E : Ent D) (Dx : DivX D) (X : Inst D L) (K : Consts) (ce : ErrC) : Prop :=
  ∀ u μ (w : D.what₂.places.Pl), LevelFree Dx u μ w →
    ((IsResidueClassZero D (D.what₂.places.resChar w) ∧ HEv D (D.what₂.places.resChar w)) ∨ IsSg D (D.what₂.places.resChar w)) →
    (D.what₂.places.resChar w : ℝ) ≤ L.sc.X'' D.R.n → ∀ i < D.R.m,
      EntGe E u μ w i (∑ r ∈ repsPl X (D.what₂.places.resChar w), betaI X K ce (i + 1) (D.what₂.places.resChar w) r)
def EntriesAtC (E : Ent D) (Dx : DivX D) (L : SizeData₂ D) (C : ℝ) : Prop :=
  ∀ u μ (w : D.what₂.places.Pl), LevelFree Dx u μ w → IsResidueClassZero D (D.what₂.places.resChar w) →
    hP D (D.what₂.places.resChar w) = 0 → (D.what₂.places.resChar w : ℝ) ≤ L.sc.X'' D.R.n → ∀ i < D.R.m,
      EntGe E u μ w i (product_zeroth_first_parts.rho (D.what₂.places.resChar w) * (∑ z : Pl D, E.size u i z) -
        C * ((D.R.f : ℝ) * D.R.N i * D.R.N (i + 1) * (Real.logb (D.what₂.places.resChar w) (L.sc.a ^ 2) + 1)))
def lowCs (L : SizeData₂ D) (j p : ℕ) : ℝ :=
  (∑ z ∈ kindBC D p, FOrb D j p z) / (nP D p : ℝ) -
    ((D.R.k : ℝ) - 1) * (∑ z ∈ kindBC D p, wPl D j z) / (p : ℝ) ^ 3 - 8 * (∑ z ∈ kindBC D p, wPl D j z) / p -
    3 * (D.R.f : ℝ) * Nm D ^ 2 * Real.logb p L.sc.a
def ScaledGeneratorsInSup (E : Ent D) (L : SizeData₂ D) (K : Consts) (ce : ErrC) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], 5 ≤ p → IsCs D p → (p : ℝ) ≤ L.sc.X'' D.R.n → ∀ u, ∀ i < D.R.m,
    (∀ Th, EvenConditionsAllReal D p Th → product_zeroth_first_parts.KvalGe (D.R.N i) (D.R.N (i + 1)) p (E.nu u i) Th (lowCs L (i + 1) p)) ∧
    (ce.Large → FInert D (i + 1) p - EatI L K ce (i + 1) p ≤ lowCs L (i + 1) p)
def EntriesAtDiscriminant (E : Ent D) (Dx : DivX D) : Prop :=
  ∀ u μ (w : D.what₂.places.Pl), LevelFree Dx u μ w → D.host.cls (D.what₂.places.resChar w) = PrimeClass.ramD →
    ∀ i < D.R.m, EntGe E u μ w i (-((∑ t : HH D, ctD D u (i + 1) t) / 2))
def OrbitSumBound (X : Inst D L) (K : Consts) (ce : ErrC) : Prop :=
  ∀ p : ℕ, p.Prime → ((IsResidueClassZero D p ∧ HEv D p) ∨ IsSg D p) → ∀ j ∈ SizeData₂.lifts D,
    (∑ t0 ∈ reps X p, max (g0 X K (aL L) (bL L) p j t0) 0) + FInert D j p - EatI L K ce j p ≤
      ∑ r ∈ repsPl X p, betaI X K ce j p r
def ValuationSumBound (E : Ent D) (L : SizeData₂ D) (ce : ErrC) (C : ℝ) : Prop :=
  ∀ p : ℕ, p.Prime → 5 ≤ p → IsResidueClassZero D p → hP D p = 0 → (p : ℝ) ≤ L.sc.X'' D.R.n → ∀ u, ∀ i < D.R.m,
    FInert D (i + 1) p - EatC L ce (i + 1) p ≤ product_zeroth_first_parts.rho p * (∑ z : Pl D, E.size u i z) -
      C * ((D.R.f : ℝ) * D.R.N i * D.R.N (i + 1) * (Real.logb p (L.sc.a ^ 2) + 1))
def OneLiftInertBound (D : D7) (L : SizeData₂ D) (X : Inst D L) (K : Consts) (Dx : DivX D) (T : TwForms D) (lev : LevelData D) (Xe : ErrX D)
    (ce : ErrC) (sp : ℝ) : Prop :=
  L.FDef → ErrDefs D L Xe lev K ce → ∀ u (w : D.what₂.places.Pl), D.what₂.places.resChar w ≠ (D.mem u).A.T →
    ((IsResidueClassZero D (D.what₂.places.resChar w) ∧ hP D (D.what₂.places.resChar w) ≠ 0) ∨ IsSg D (D.what₂.places.resChar w)) →
    ¬ Exc D (D.what₂.places.resChar w) → (D.what₂.places.resChar w : ℝ) ≤ L.sc.X'' D.R.n →
    ∀ μ, DV.Used D μ → D.what₂.places.resChar w ∉ Dx.Qp μ → ∀ i < D.R.m,
      KGe T u μ w i (WeilJacquetShalikaLaw.g0S X K (D.what₂.places.resChar w) (i + 1) + (L.F (i + 1) w - ES L Xe K ce u (i + 1) w) +
        (if i = 0 then sp else 0) * vDG D u w)
def OneLiftAtC (D : D7) (L : SizeData₂ D) (K : Consts) (Dx : DivX D) (T : TwForms D) (lev : LevelData D) (Xe : ErrX D) (ce : ErrC)
    (sp : ℝ) : Prop :=
  L.FDef → ErrDefs D L Xe lev K ce → ∀ u (w : D.what₂.places.Pl), D.what₂.places.resChar w ≠ (D.mem u).A.T →
    IsResidueClassZero D (D.what₂.places.resChar w) → hP D (D.what₂.places.resChar w) = 0 → ¬ Exc D (D.what₂.places.resChar w) →
    (D.what₂.places.resChar w : ℝ) ≤ L.sc.X'' D.R.n →
    ∀ μ, DV.Used D μ → D.what₂.places.resChar w ∉ Dx.Qp μ → ∀ i < D.R.m,
      KGe T u μ w i ((L.F (i + 1) w - EatC L ce (i + 1) (D.what₂.places.resChar w) - vDG D u w) +
        (if i = 0 then sp else 0) * vDG D u w)
def OneLiftAtDiscriminant (D : D7) (L : SizeData₂ D) (K : Consts) (Dx : DivX D) (T : TwForms D) (lev : LevelData D) (Xe : ErrX D) (ce : ErrC)
    (sp : ℝ) : Prop :=
  L.FDef → ErrDefs D L Xe lev K ce → ∀ u (w : D.what₂.places.Pl), D.what₂.places.resChar w ≠ (D.mem u).A.T →
    D.host.cls (D.what₂.places.resChar w) = PrimeClass.ramD →
    ∀ μ, DV.Used D μ → D.what₂.places.resChar w ∉ Dx.Qp μ → ∀ i < D.R.m,
      KGe T u μ w i ((L.F (i + 1) w - EatD D (i + 1) - vDG D u w) + (if i = 0 then sp else 0) * vDG D u w)
def NoOperatorOrbitBound (D : D7) (L : SizeData₂ D) (X : Inst D L) (K : Consts) (Dx : DivX D) (T : TwForms D) (lev : LevelData D) (Xe : ErrX D)
    (ce : ErrC) (sp : ℝ) : Prop :=
  L.FDef → ErrDefs D L Xe lev K ce → ∀ u (w : D.what₂.places.Pl), D.what₂.places.resChar w ≠ (D.mem u).A.T →
    ((IsResidueClassZero D (D.what₂.places.resChar w) ∧ hP D (D.what₂.places.resChar w) ≠ 0) ∨ IsSg D (D.what₂.places.resChar w)) →
    ¬ Exc D (D.what₂.places.resChar w) → (D.what₂.places.resChar w : ℝ) ≤ L.sc.X'' D.R.n →
    ∀ μ, DV.Used D μ → D.what₂.places.resChar w ∉ Dx.Qp μ → ∀ x ∈ LT.Sram D u w,
      ColGe T u μ w x ((∑ j ∈ SizeData₂.lifts D, WeilJacquetShalikaLaw.g0S X K (D.what₂.places.resChar w) j) + lowS L Xe K ce sp u w)
def JetConsequence (D : D7) (L : SizeData₂ D) (K : Consts) (Dx : DivX D) (T : TwForms D) (lev : LevelData D) (Xe : ErrX D) (ce : ErrC)
    (sp : ℝ) : Prop :=
  L.FDef → ErrDefs D L Xe lev K ce → ∀ u (w : D.what₂.places.Pl), D.what₂.places.resChar w ≠ (D.mem u).A.T →
    IsResidueClassZero D (D.what₂.places.resChar w) → hP D (D.what₂.places.resChar w) = 0 → ¬ Exc D (D.what₂.places.resChar w) →
    (D.what₂.places.resChar w : ℝ) ≤ L.sc.X'' D.R.n →
    ∀ μ, DV.Used D μ → D.what₂.places.resChar w ∉ Dx.Qp μ → ∀ x ∈ LT.Sram D u w,
      ColGe T u μ w x ((∑ j ∈ SizeData₂.lifts D, (L.F j w - EatC L ce j (D.what₂.places.resChar w) - vDG D u w)) + sp * vDG D u w)
def ValuationAtDiscriminant (D : D7) (L : SizeData₂ D) (K : Consts) (Dx : DivX D) (T : TwForms D) (lev : LevelData D) (Xe : ErrX D) (ce : ErrC)
    (sp : ℝ) : Prop :=
  L.FDef → ErrDefs D L Xe lev K ce → ∀ u (w : D.what₂.places.Pl), D.what₂.places.resChar w ≠ (D.mem u).A.T →
    D.host.cls (D.what₂.places.resChar w) = PrimeClass.ramD →
    ∀ μ, DV.Used D μ → D.what₂.places.resChar w ∉ Dx.Qp μ → ∀ x ∈ LT.Sram D u w,
      ColGe T u μ w x ((∑ j ∈ SizeData₂.lifts D, (L.F j w - EatD D j - vDG D u w)) + sp * vDG D u w)
def LiftIntegrality (D : D7) (Dx : DivX D) (T : TwForms D) (sp : ℝ) : Prop :=
  DGamDef D → ∀ u (w : D.what₂.places.Pl), D.what₂.places.resChar w ≠ D.host.d →
    D.what₂.places.resChar w ∉ ({D.host.g 0, D.host.g 1} : Finset ℕ) →
    D.what₂.places.resChar w ≠ (D.mem u).A.T → ∀ i < D.R.m,
    KGe0 D u w i (-((if i = 0 then 1 - sp else 1) * vDG D u w)) ∧
    ∀ μ, DV.Used D μ → μ ≠ D.what₂.mu0 → D.what₂.places.resChar w ∉ Dx.Qp μ →
      KGeTw T u μ w i (-((if i = 0 then 1 - sp else 1) * vDG D u w))
def JetTie (E : Ent D) (Dx : DivX D) (Xp : product_zeroth_first_parts.Prov D) : Prop :=
  (∀ u μ (w : D.what₂.places.Pl) (h : OrbOK D (D.what₂.places.resChar w)), LevelFree Dx u μ w →
    ((IsResidueClassZero D (D.what₂.places.resChar w) ∧ HEv D (D.what₂.places.resChar w)) ∨ IsSg D (D.what₂.places.resChar w)) →
    ∀ i < D.R.m, ∀ L L' z, ∃ σ : D.jet.Sit, D.jet.jOf σ = i + 1 ∧
      Xp.loc σ = orbLoc E (D.what₂.places.resChar w) h u i z (restr D (D.what₂.places.resChar w) z (E.Th u μ w i L L'))) ∧
  ∀ u μ (w : D.what₂.places.Pl) (h5 : 5 ≤ D.what₂.places.resChar w), LevelFree Dx u μ w →
    IsResidueClassZero D (D.what₂.places.resChar w) → hP D (D.what₂.places.resChar w) = 0 →
    ∀ i < D.R.m, ∀ L L' z, ∃ σ : D.jet.Sit1, D.jet.j1Of σ = i + 1 ∧
      Xp.loc1 σ = oneLoc E (D.what₂.places.resChar w) h5 u i z (restr1 D (D.what₂.places.resChar w) z (E.Th u μ w i L L'))
def AdmK (D : D7) (L : SizeData₂ D) (X : Inst D L) (K : Consts) (Dx : DivX D) (E : Ent D) (ce : ErrC) (C6 Cd : ℝ) : Prop :=
  OrbitParityCond D ∧ TypePrimeNotDiscriminant D ∧ EvenConditionsInert E Dx ∧ EvenConditionsAtC E Dx ∧ OrbitLetterBoundsAll C6 Cd ∧ OrbitBoundWithoutOperator E X K ∧ JetIntegralityBis E Dx ∧ ThetaKernelShapeAtD E Dx ∧
    Shape D L X E ∧ CLarge C6 Cd K ce
def admitted (D : D7) (L : SizeData₂ D) (X : Inst D L) (K : Consts) (Dx : DivX D) (T : TwForms D) (E : Ent D) (ce : ErrC) (sp C6 Cd : ℝ) :
    Prop :=
  KForm E Dx T sp ∧ AdmK D L X K Dx E ce C6 Cd
def AdmV (D : D7) (L : SizeData₂ D) (X : Inst D L) (K : Consts) (Dx : DivX D) (T : TwForms D) (E : Ent D) (V : Vals D Dx T) (ce : ErrC)
    (sp C6 Cd : ℝ) : Prop :=
  EntPair E Dx T V ∧ KFi D T ∧ SupSpansPsiPart D sp ∧ AdmK D L X K Dx E ce C6 Cd
def Conclusion₂ (D : D7) (L : SizeData₂ D) (X : Inst D L) (K : Consts) (Dx : DivX D) (T : TwForms D) (E : Ent D) (lev : LevelData D)
    (Xe : ErrX D) (ce : ErrC) (sp C : ℝ) : Prop :=
  ValuationComposition D T ∧ OrbitsAddLowerBound E ∧ OrbitsAddAtConjugate E ∧ OrbitRestriction E ∧ OrbitRestrictionAtConjugate E ∧ OrbitValuationBound E X K ce ∧ EntriesAtInert E Dx X K ce ∧ EntriesAtC E Dx L C ∧
    EntriesAtDiscriminant E Dx ∧ OrbitSumBound X K ce ∧ ValuationSumBound E L ce C ∧ OneLiftInertBound D L X K Dx T lev Xe ce sp ∧ OneLiftAtC D L K Dx T lev Xe ce sp ∧
    OneLiftAtDiscriminant D L K Dx T lev Xe ce sp ∧ NoOperatorOrbitBound D L X K Dx T lev Xe ce sp ∧ JetConsequence D L K Dx T lev Xe ce sp ∧
    ValuationAtDiscriminant D L K Dx T lev Xe ce sp ∧ LiftIntegrality D Dx T sp
def Stmt (D : D7) (L : SizeData₂ D) (X : Inst D L) (K : Consts) (Dx : DivX D) (C6 Cd : ℝ) : Prop :=
  ∀ (T : TwForms D) (E : Ent D) (lev : LevelData D) (Xe : ErrX D) (ce : ErrC), ∀ sp ∈ ({0, 1} : Set ℝ),
    admitted D L X K Dx T E ce sp C6 Cd → Conclusion₂ D L X K Dx T E lev Xe ce sp Cd
def LiftBoundsWithValues (D : D7) (L : SizeData₂ D) (X : Inst D L) (K : Consts) (Dx : DivX D) (C6 Cd : ℝ) : Prop :=
  ∀ (T : TwForms D) (E : Ent D) (V : Vals D Dx T) (lev : LevelData D) (Xe : ErrX D) (ce : ErrC), ∀ sp ∈ ({0, 1} : Set ℝ),
    AdmV D L X K Dx T E V ce sp C6 Cd → KForm E Dx T sp ∧ Conclusion₂ D L X K Dx T E lev Xe ce sp Cd
def KudlaFamilyStatement (C6 Cd : ℝ) {eps : ℝ} (Fm : Formalism.MainNotions.FamP eps) : Prop :=
  ∀ x (_hx : Fm.x1 < x) (i : Fm.Ix x), Stmt (Fm.D x i) (Fm.L x i) (Fm.Gx x i) Fm.GK (Fm.X x i) C6 Cd
section Layer
variable {u : D.what₂.Word} {C : ColumnChain D.R D.what₂.Tau (D.hcW u)} {A : ColumnsAtT D.R C} {P : PeriodMap D.R C}
  {M : MemberForms D.what₂.LL D.what₂.embLL D.what₂.places D.what₂.Tau (D.hcW u) C A P} {w : D.what₂.places.Pl}
end Layer
section V
variable {w : D.what₂.places.Pl} {V : Type} [AddCommGroup V] [Module D.what₂.LL V] [Module (𝓞 D.what₂.LL) V]
  {Λ : Submodule (𝓞 D.what₂.LL) V}
end V
section Chain
variable {u : D.what₂.Word} {C : ColumnChain D.R D.what₂.Tau (D.hcW u)} {A : ColumnsAtT D.R C} {P : PeriodMap D.R C}
  (M : MemberForms D.what₂.LL D.what₂.embLL D.what₂.places D.what₂.Tau (D.hcW u) C A P) (w : D.what₂.places.Pl)
end Chain
def Core (D : D7) (L : SizeData₂ D) (X : Inst D L) (K : Consts) (Dx : DivX D) (E : Ent D) (ce : ErrC) (C : ℝ) : Prop :=
  OrbitsAddLowerBound E ∧ OrbitsAddAtConjugate E ∧ OrbitRestriction E ∧ OrbitRestrictionAtConjugate E ∧ OrbitValuationBound E X K ce ∧ EntriesAtDiscriminant E Dx ∧ ValuationSumBound E L ce C ∧ ScaledGeneratorsInSup E L K ce
section Ker
variable {Dx : DivX D} {T : TwForms D}
def ofKer (hν : NuRowOK D) (Ek : KerEnt D Dx T) (ep : ∀ w : D.what₂.places.Pl, ℂ_[D.what₂.places.resChar w])
    (be : ∀ w : D.what₂.places.Pl, Pl D → MvPowerSeries (ZMod (nP D (D.what₂.places.resChar w))) ℂ_[D.what₂.places.resChar w])
    (sg : ∀ w : D.what₂.places.Pl, Pl D → ℂ_[D.what₂.places.resChar w]) : Ent D where
  nu := nuD D
  nu_row := hν
  nu_rows := nuD_rows D
  Th := Ek.Th
  ep := ep
  be := be
  sg := sg
def KmapRat (Ek : KerEnt D Dx T) : Prop :=
  ∀ u μ (w : D.what₂.places.Pl), DV.Used D μ → LevFree Dx u μ w → ∀ i < D.R.m, ∀ (c : (D.chTw u μ).cls i) (c' : (D.chTw u μ).cls (i + 1))
    (v : Ek.VQ u μ i c), ∃ v' : Ek.VQ u μ (i + 1) c', Ek.ev u μ (i + 1) c' v' = (D.chTw u μ).Kmap i c c' (Ek.ev u μ i c v)
def Mu0Tie (D : D7) (T : TwForms D) : Prop :=
  ∀ u (w : D.what₂.places.Pl) (i : ℕ), i < D.R.m → ∀ s : ℝ, KGeTw T u D.what₂.mu0 w i s → KGe0 D u w i s
def KernelFormRational (hν : NuRowOK D) (Ek : KerEnt D Dx T) (sp : ℝ) : Prop :=
  ConclusionW D → Ek.UnUnit → KmapRat Ek → KFi D T → SupSpansPsiPart D sp → ∀ ep be sg, KForm (ofKer hν Ek ep be sg) Dx T sp
section Norm
variable (w : D.what₂.places.Pl) (iL : D.what₂.LL →+* ℂ_[D.what₂.places.resChar w])
  (hint : ∀ x, x ∈ intW D.what₂.places w ↔ ‖iL x‖ ≤ 1)
end Norm
def EntK (E : KerEnt D Dx T) (u : D.what₂.Word) (μ : D.what₂.Tup) (w : D.what₂.places.Pl) (i : ℕ) (B : ℝ) : Prop :=
  ∀ (c : (D.chTw u μ).cls i) (c' : (D.chTw u μ).cls (i + 1)),
    product_zeroth_first_parts.ExpansionCoeffValuationGe (D.R.N i) (D.R.N (i + 1)) (D.what₂.places.resChar w) (nuD D u i) (E.Th u μ w i c c') B
def SB (E : KerEnt D Dx T) : Prop :=
  ∀ u μ (w : D.what₂.places.Pl) (i : ℕ) c c' (B : ℝ),
    product_zeroth_first_parts.KvalGe (D.R.N i) (D.R.N (i + 1)) (D.what₂.places.resChar w) (nuD D u i) (E.Th u μ w i c c') B →
    product_zeroth_first_parts.ExpansionCoeffValuationGe (D.R.N i) (D.R.N (i + 1)) (D.what₂.places.resChar w) (nuD D u i) (E.Th u μ w i c c') B
end Ker
end Formalism.MainNotions.OrbitPlaces
end



-- Prove2me | Definitions.hex_82.hex_57.Def_Development_AbelianVarietyTheory_Definitions_Divisors_BplusOfEquivariant
-- name    : Development_AbelianVarietyTheory_Definitions_Divisors_BplusOfEquivariant
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-04T07:56:00.134619+00:00
-- url     : https://prove2.me/theorems/82574f85-a3cf-541a-b504-28223b250d31
-- title:
--   Bplus Of Equivariant
-- statement:
--   Definitions and structural lemmas for Bplus Of Equivariant, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/BplusOfEquivariant.lean

import Mathlib
import Definitions.hex_a6.hex_de.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksChar
import Definitions.hex_f9.hex_f7.Def_Development_AbelianVarietyTheory_Definitions_Divisors_BasePlaceNotMemChiGridBadPlaces
import Definitions.hex_36.hex_30.Def_Development_AbelianVarietyTheory_Counterexamples_HeightSurvey_EmbRelExistsUnique
import Definitions.hex_37.hex_39.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsUnitOfCocompact
import Definitions.hex_ba.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GridFirstColumnSpaceRankSignatureSelfDual
import Definitions.hex_3b.hex_3d.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NatCastSmulMemHatL
import Theorems.hex_a0.hex_26.Thm_Formalism_BasicNotions_DGamDef_one
import Theorems.hex_26.hex_b0.Thm_Formalism_DivisionValues_FinitelyNonzeroLinear_Fnl_sum
import Theorems.hex_ef.hex_5e.Thm_Formalism_GradedWeylDivisibility_CoeffHom_one
import Theorems.hex_f6.hex_73.Thm_Formalism_HermitianLatticeCounting_P_GoodMap_comp
import Theorems.hex_d7.hex_18.Thm_Formalism_L2_Col_Fields_Ok_core
import Theorems.hex_72.hex_54.Thm_Formalism_L2_DIV_FirstCols_isom
import Theorems.hex_86.hex_00.Thm_Formalism_ThetaLiftIndependence_GaussOperatorLemmas_core
import Theorems.hex_83.hex_29.Thm_GlobalTheory_AutFunCounterexample_embRel_existsUnique
import Theorems.hex_db.hex_0a.Thm_GlobalTheory_ChiGrid_colY_lt
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_91.hex_4a.Thm_UpperTheory_MU_neg

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links
open IsDedekindDomain NumberField MeasureTheory GlobalTheory.ChiGrid
namespace GlobalTheory.FunObj
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {T : Type} {L : LevCh D T} {sc : Consts}
def levCol (L : LevCh D T) (t : T) (j : ℕ) : Subgroup (GL (Fin (columnBlock L (j + 1)).sp.rank) (Lev.EAf D)) :=
  if h : j + 1 < D.R.m then
    cast (by rw [colY_lt L h])
      (Formalism.L2.DIV.lev D.sp.cm (Yc D (j + 1)).gram (L.βY (j + 1)) (L.datYt t (j + 1) L.triv))
  else cast (by rw [columnBlock, if_neg h]) (Formalism.L2.DIV.lev D.sp.cm D.sp.X'.gram L.βX (L.datXt t))
def levJ (G : GridData L sc) (t : T) : ∀ X : Node, Subgroup (GL (Fin (G.V X).rank) (Lev.EAf D))
  | .grid i 0 => G.levCong (.grid i 0)
  | .grid 0 (j + 1) => levCol L t j
  | .grid (i + 1) (j + 1) => G.levMax (.grid (i + 1) (j + 1))
  | .core i => G.levCong (.core i)
  | .top 0 => G.levCong (.top 0)
  | .top (j + 1) => G.levMax (.top (j + 1))
structure Vol (G : GridData L sc) where

  ν : ∀ X : Node, Measure (GA D (G.V X))

  fd : ∀ X : Node, Set (GA D (G.V X))

  νN : Measure (NFlag (G.V (.grid D.R.m 0)) G.besTop.e)

  fdN : Set (NFlag (G.V (.grid D.R.m 0)) G.besTop.e)
variable {G : GridData L sc}
def Vol.IsAt (M : Vol G) (X : Node) (K : Subgroup (GL (Fin (G.V X).rank) (Lev.EAf D))) : Prop :=
  if X.neg D.R.m = 0 then IsMeasDef (G.V X) K (M.ν X) (M.fd X) else Lev.IsMeasFD (G.V X) K (M.ν X) (M.fd X)
structure Vol.IsRow (M : Vol G) : Prop where

  row : ∀ i, i ≤ D.R.m → M.IsAt (.grid i 0) (G.levCong (.grid i 0))

  top : M.IsAt (.top 0) G.Kplus

  unip : GlobalTheory.Per.IsUnitN _ G.besTop.e M.νN M.fdN
structure Vol.Is (M : Vol G) (t : T) : Prop where

  vtx : ∀ X : Node, X.InRange D.R.m → M.IsAt X (levJ G t X)

  unip : GlobalTheory.Per.IsUnitN _ G.besTop.e M.νN M.fdN
abbrev Sch (G : GridData L sc) (a : Arrow T) : Type := WO (G.pS a.pair) (G.pT a.pair) → ℂ
abbrev Fn (G : GridData L sc) (X : Node) : Type := GA D (G.V X) → ℂ
variable (W : G.Weil) (M : Vol G)
def liftA (a : Arrow T) (f : Sch G a) (F : Fn G a.src) : Fn G a.tgt :=
  Lift.liftInt (M.ν a.src) (M.fd a.src) (fun h g f => W.kerA a f g h) f F
def LiftConv (a : Arrow T) (f : Sch G a) (F : Fn G a.src) : Prop :=
  ∀ h, IntegrableOn (fun g => W.kerA a f g h * F g) (M.fd a.src) (M.ν a.src)
inductive Path (T : Type) (X : Node) : Node → Type

  | nil : Path T X X

  | snoc (a : Arrow T) (p : Path T X a.src) : Path T X a.tgt
namespace Path
variable {X Y Z : Node}
abbrev one (a : Arrow T) : Path T a.src a.tgt := .snoc a .nil
noncomputable def comp (p : Path T X Y) : ∀ {Z : Node}, Path T Y Z → Path T X Z
  | _, .nil => p
  | _, .snoc a q => .snoc a (comp p q)
noncomputable def arrows : ∀ {Y : Node}, Path T X Y → List (Arrow T)
  | _, .nil => []
  | _, .snoc a p => p.arrows ++ [a]
noncomputable def Fam (S : Arrow T → Type) : ∀ {Y : Node}, Path T X Y → Type
  | _, .nil => Unit
  | _, .snoc a p => p.Fam S × S a
noncomputable def Fam.append {S : Arrow T → Type} {p : Path T X Y} (d : p.Fam S) :
    ∀ {Z : Node} {q : Path T Y Z}, q.Fam S → (p.comp q).Fam S
  | _, .nil, _ => d
  | _, .snoc _ _, e => (Fam.append d e.1, e.2)
noncomputable def Fam.zip {S S' S'' : Arrow T → Type} (φ : ∀ a, S a → S' a → S'' a) :
    ∀ {Y : Node} {p : Path T X Y}, p.Fam S → p.Fam S' → p.Fam S''
  | _, .nil, _, _ => ()
  | _, .snoc a _, d, e => (Fam.zip φ d.1 e.1, φ a d.2 e.2)
noncomputable def Fam.All {S : Arrow T → Type} (P : ∀ a, S a → Prop) : ∀ {Y : Node} {p : Path T X Y}, p.Fam S → Prop
  | _, .nil, _ => True
  | _, .snoc a _, d => Fam.All P d.1 ∧ P a d.2
end Path
noncomputable def rowPath (T : Type) (j : ℕ) : ∀ n, Path T (.grid 0 j) (.grid n j)
  | 0 => .nil
  | n + 1 => .snoc (.right n j) (rowPath T j n)
noncomputable def downPath (t : T) (i : ℕ) : ∀ n, Path T (.grid i n) (.grid i 0)
  | 0 => .nil
  | n + 1 => (Path.one (.down t i n)).comp (downPath t i n)
def givenPath (t : T) (m : ℕ) : Path T (.grid 0 m) (.grid m 0) := (downPath t 0 m).comp (rowPath T 0 m)
def oppPath (t : T) (m : ℕ) : Path T (.grid 0 m) (.grid m 0) := (rowPath T m m).comp (downPath t m m)
noncomputable def rowFam {S : Arrow T → Type} (j : ℕ) : ∀ n, (∀ i : Fin n, S (.right i j)) → (rowPath T j n).Fam S
  | 0, _ => ()
  | n + 1, f => (rowFam j n fun i => f i.castSucc, f (Fin.last n))
noncomputable def downFam {S : Arrow T → Type} (t : T) (i : ℕ) : ∀ n, (∀ j : Fin n, S (.down t i j)) → (downPath t i n).Fam S
  | 0, _ => ()
  | n + 1, f => Path.Fam.append (p := Path.one (.down t i n)) ((), f (Fin.last n)) (downFam t i n fun j => f j.castSucc)
variable {X Y Z : Node}
abbrev PureT (G : GridData L sc) (p : Path T X Y) : Type := p.Fam (Sch G)
abbrev TotT (G : GridData L sc) (p : Path T X Y) : Type := PureT G p →₀ ℂ
abbrev PolT (G : GridData L sc) (p : Path T X Y) : Type :=
  p.Fam fun a => PolF D (G.pT a.pair).rank (G.pS a.pair).rank
noncomputable def liftP : ∀ {Y : Node} (p : Path T X Y), PureT G p → Fn G X → Fn G Y
  | _, .nil, _, F => F
  | _, .snoc a p, d, F => liftA W M a d.2 (liftP p d.1 F)
noncomputable def PathConv : ∀ {Y : Node} (p : Path T X Y), PureT G p → Fn G X → Prop
  | _, .nil, _, _ => True
  | _, .snoc a p, d, F => PathConv p d.1 F ∧ LiftConv W M a d.2 (liftP W M p d.1 F)
def liftT (p : Path T X Y) (τ : TotT G p) (F : Fn G X) : Fn G Y := τ.sum fun d c => c • liftP W M p d F
def TotConv (p : Path T X Y) (τ : TotT G p) (F : Fn G X) : Prop := ∀ d ∈ τ.support, PathConv W M p d F
def tensT {p : Path T X Y} (τi : PolT G p →₀ ℂ) (τf : TotT G p) : TotT G p :=
  τi.sum fun P c => τf.sum fun d c' =>
    Finsupp.single (Path.Fam.zip (fun a (f : Sch G a) Q => W.fock a.pair f Q) d P) (c * c')
def rowDatum (ρ : G.RealVec) (Φ : G.Datum) : PureT G (rowPath T 0 D.R.m) := rowFam 0 D.R.m (W.datum ρ Φ)
def thetaChi (ρ : G.RealVec) (Φ : G.Datum) (u : GA D (Yc D 0) → ℂ) : Fn G (.grid D.R.m 0) :=
  liftP W M (rowPath T 0 D.R.m) (rowDatum W ρ Φ) u
def ThetaConv (ρ : G.RealVec) (Φ : G.Datum) (u : GA D (Yc D 0) → ℂ) : Prop :=
  PathConv W M (rowPath T 0 D.R.m) (rowDatum W ρ Φ) u
def stabilizerEmbedding {A B : HSp D} {c : ℕ} {ε : D.host.E} (d : HermitianOrthogonalExtensionData A B c ε) (h : GA D A) : GA D B :=
  (GlobalTheory.AutFunCounterexample.embRel_existsUnique B A d.ι d.isom h).choose
variable (G) in

def embTop : GA D (G.V (.top 0)) → GA D (G.V (.grid D.R.m 0)) :=
  stabilizerEmbedding (G.rowDec 0 (by have := D.R.two_le_m; omega))
def besInt (φ : Fn G (.top 0)) (F : Fn G (.grid D.R.m 0)) (h : GA D (G.V (.top 0)))
    (n : NFlag (G.V (.grid D.R.m 0)) G.besTop.e) : ℂ :=
  φ h * F ((n : GA D _) * embTop G h) * star (besChar W.ψ G.besTop (n : GA D _))
def Bplus (φ : Fn G (.top 0)) (F : Fn G (.grid D.R.m 0)) : ℂ :=
  ∫ h in M.fd (.top 0), ∫ n in M.fdN, besInt W φ F h n ∂M.νN ∂M.ν (.top 0)
def BplusConv (φ : Fn G (.top 0)) (F : Fn G (.grid D.R.m 0)) : Prop :=
  (∀ h, IntegrableOn (besInt W φ F h) M.fdN M.νN) ∧
    IntegrableOn (fun h => ∫ n in M.fdN, besInt W φ F h n ∂M.νN) (M.fd (.top 0)) (M.ν (.top 0))
def pairVec {V : HSp D} (c : CoefA V) (ξ : Module.Dual ℂ c.W) : (Bridge.Gf V → c.W) →ₗ[ℂ] (GA D V → ℂ) :=
  ξ.compLeft _ ∘ₗ c.ext
def fPsiPhi (ρ : G.RealVec) {c : CoefA (G.V (.top 0))} (ξ : Module.Dual ℂ c.W) (Ψ : Bridge.Gf (G.V (.top 0)) → c.W)
    (Φ : G.Datum) (u : GA D (Yc D 0) → ℂ) : ℂ :=
  Bplus W M (pairVec c ξ Ψ) (thetaChi W M ρ Φ u)
def FConv (ρ : G.RealVec) {c : CoefA (G.V (.top 0))} (ξ : Module.Dual ℂ c.W) (Ψ : Bridge.Gf (G.V (.top 0)) → c.W)
    (Φ : G.Datum) (u : GA D (Yc D 0) → ℂ) : Prop :=
  ThetaConv W M ρ Φ u ∧ BplusConv W M (pairVec c ξ Ψ) (thetaChi W M ρ Φ u)
example (t : T) : (givenPath t 2).arrows = [.down t 0 1, .down t 0 0, .right 0 0, .right 1 0] ∧
    (oppPath t 2).arrows = [.right 0 2, .right 1 2, .down t 2 1, .down t 2 0] := ⟨rfl, rfl⟩
example (f : ∀ i : Fin 2, Sch G (.right i 0)) (u : Fn G (.grid 0 0)) :
    liftP W M (rowPath T 0 2) (rowFam 0 2 f) u = liftA W M (.right 1 0) (f 1) (liftA W M (.right 0 0) (f 0) u) := rfl
end GlobalTheory.FunObj
end



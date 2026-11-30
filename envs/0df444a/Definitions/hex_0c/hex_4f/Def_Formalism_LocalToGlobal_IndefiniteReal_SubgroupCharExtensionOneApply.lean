-- Prove2me | Definitions.hex_0c.hex_4f.Def_Formalism_LocalToGlobal_IndefiniteReal_SubgroupCharExtensionOneApply
-- name    : Formalism_LocalToGlobal_IndefiniteReal_SubgroupCharExtensionOneApply
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-28T12:03:38.757122+00:00
-- url     : https://prove2.me/theorems/0c4ff226-57f3-5623-879f-ac023069fe48
-- title:
--   Subgroup Char Extension One Apply
-- statement:
--   Definitions and structural lemmas for Subgroup Char Extension One Apply, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/SubgroupCharExtensionOneApply.lean

import Definitions.hex_c2.hex_29.Def_Formalism_LocalToGlobal_BesselHermitianTheta_DefsReal
import Definitions.hex_e7.hex_7c.Def_Formalism_LocalToGlobal_BesselHermitianTheta_MinfDensity
import Definitions.hex_b8.hex_eb.Def_Formalism_LocalToGlobal_Divisibility_DefGroup
import Theorems.hex_e9.hex_cf.Thm_Formalism_BasicNotions_Loc_GoodCoef_good

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice MeasureTheory IsDedekindDomain NumberField Matrix Formalism.L2.Theta
open scoped TensorProduct
namespace Formalism.IndefR.Lev
attribute [local instance] Formalism.BasicNotions.Host.cmStar
abbrev EAf (D : D7) : Type := D.host.E ⊗[D.host.F] Formalism.L2.Herm.Af D.host.F
def swapAE (D : D7) : Af D.host.F ⊗[D.host.F] D.host.E →+* EAf D :=
  (Algebra.TensorProduct.comm D.host.F (Af D.host.F) D.host.E).toAlgHom.toRingHom
variable {D : D7}
def finE (V : HSp D) : GA D V →* GL (Fin V.rank) (EAf D) :=
  (Formalism.UG.bc (swapAE D)).comp (finHom V)
def levA (V : HSp D) (K : Subgroup (GL (Fin V.rank) (EAf D))) : Subgroup (GA D V) :=
  GfC V ⊓ K.comap (finE V)
inductive Frm
  | A
  | B
  deriving DecidableEq
def datY (n r t j : ℕ) (hr : r ≤ n) (Pg Q : Finset (Formalism.L2.DIV.Pl D.host.E)) (P : Formalism.L2.DIV.LevelP Pg r ℂ)
    (χ : ℕ → ∀ PP : Formalism.L2.DIV.Pl D.host.E, (Formalism.L2.DIV.kP PP)ˣ →* ℂˣ) (ξ : ∀ PP : Formalism.L2.DIV.Pl D.host.E, (Formalism.L2.DIV.kP PP)ˣ →* ℂˣ) (fr : Frm) :
    Formalism.L2.DIV.LevDat D.host.E ℂ n where
  r := r
  hr := hr
  t := t
  s := j
  Pg := Pg
  Q := Q
  P := if fr = Frm.B then P else P.conj
  cg := if fr = Frm.B then χ else fun c PP => (χ c PP)⁻¹
  xq := if fr = Frm.B then fun PP => (ξ PP)⁻¹ else ξ
def datW (r : ℕ) (Pg : Finset (Formalism.L2.DIV.Pl D.host.E)) (P : Formalism.L2.DIV.LevelP Pg r ℂ) (fr : Frm) : Formalism.L2.DIV.LevDat D.host.E ℂ r where
  r := r
  hr := le_rfl
  t := 1
  s := 0
  Pg := Pg
  Q := ∅
  P := if fr = Frm.B then P else P.conj
  cg := fun _ _ => 1
  xq := fun _ => 1
def withP {n : ℕ} (L : Formalism.L2.DIV.LevDat D.host.E ℂ n) (P' : Formalism.L2.DIV.LevelP L.Pg L.r ℂ) : Formalism.L2.DIV.LevDat D.host.E ℂ n :=
  { L with P := P' }
def flagL {n : ℕ} (L : Formalism.L2.DIV.LevDat D.host.E ℂ n) : Formalism.L2.DIV.LevDat D.host.E ℂ n :=
  withP L (Formalism.L2.DIV.LevelP.full L.Pg L.r ℂ)
def flag1L {n : ℕ} (L : Formalism.L2.DIV.LevDat D.host.E ℂ n) : Formalism.L2.DIV.LevDat D.host.E ℂ n :=
  withP L (Formalism.L2.DIV.LevelP.triv L.Pg L.r ℂ)
def levG (V : HSp D) (β : GL (Fin V.rank) (EAf D)) (L : Formalism.L2.DIV.LevDat D.host.E ℂ V.rank) : Subgroup (GA D V) :=
  levA V (Formalism.L2.DIV.lev D.sp.cm V.gram β L)
def levChi (V : HSp D) (β : GL (Fin V.rank) (EAf D)) (L : Formalism.L2.DIV.LevDat D.host.E ℂ V.rank) (κ : GA D V) : ℂ :=
  ((Formalism.L2.DIV.levFn β L (finE V κ) : ℂˣ) : ℂ)
def HasType (V : HSp D) (β : GL (Fin V.rank) (EAf D)) (L : Formalism.L2.DIV.LevDat D.host.E ℂ V.rank) (F : GA D V → ℂ) : Prop :=
  ∀ κ ∈ levG V β L, ∀ h, F (h * κ) = levChi V β L κ * F h
def KgQ (V : HSp D) (β : GL (Fin V.rank) (EAf D)) (r : ℕ) (hr : r ≤ V.rank) (Pg Q : Finset (Formalism.L2.DIV.Pl D.host.E)) :
    Subgroup (GL (Fin V.rank) (EAf D)) :=
  Formalism.L2.DIV.Kg D.sp.cm V.gram β Pg ⊓
    Formalism.L2.DIV.parLev D.sp.cm V.gram β
      { r := r, hr := hr, t := 1, s := 0, Pg := ∅, Q := Q, P := Formalism.L2.DIV.LevelP.triv ∅ r ℂ, cg := fun _ _ => 1, xq := fun _ => 1 }
def IsBaseFrame (V : HSp D) (β : GL (Fin V.rank) (EAf D)) (Λ : Submodule (𝓞 D.host.E) (Fin V.rank → D.host.E)) (N : ℕ) :
    Prop :=
  Formalism.L2.DIV.IsFrame β Λ ∧ Formalism.L2.Herm.dualL D.sp.cm V Λ = Λ ∧ 0 < N ∧
    (∀ x ∈ L0c D V, (N : D.host.E) • x ∈ Λ) ∧ ∀ x ∈ Λ, (N : D.host.E) • x ∈ L0c D V
def IsConjPl (PP PP' : Formalism.L2.DIV.Pl D.host.E) : Prop :=
  ∀ c ∈ PP.asIdeal, ∃ c' ∈ PP'.asIdeal, (c' : D.host.E) = star (c : D.host.E)
def IsTypePlaces (gp : Fin 2 → ℕ) (pb : Fin 2 → 𝓞 D.host.E) (Pg : Finset (Formalism.L2.DIV.Pl D.host.E)) : Prop :=
  Formalism.L2.DIV.IsTypeDatum gp pb ∧ Pg = Formalism.L2.DIV.primesOf (pb 0 * pb 1)
def IsTwistPlaces (gp : Fin 2 → ℕ) (Q : Finset (Formalism.L2.DIV.Pl D.host.E)) : Prop :=
  ∀ PP ∈ Q, (∃ q : ℕ, q.Prime ∧ Nat.card (Formalism.L2.DIV.kP PP) = q ∧ (q : 𝓞 D.host.E) ∉ PP.asIdeal ^ 2 ∧ ∀ i, q ≠ gp i) ∧
    ∀ PP' ∈ Q, ¬ IsConjPl PP PP'
def IsLevelLift (V : HSp D) (β : GL (Fin V.rank) (EAf D)) (L : Formalism.L2.DIV.LevDat D.host.E ℂ V.rank) (g0 : Formalism.L2.DIV.G0 L.Pg L.r)
    (κ : GA D V) : Prop :=
  κ ∈ GfC V ∧ finE V κ ∈ Formalism.L2.DIV.parLev D.sp.cm V.gram β L ∧ Formalism.L2.DIV.rTup β L (finE V κ) = g0
def IsLevelActionImage (V : HSp D) (β : GL (Fin V.rank) (EAf D)) (L : Formalism.L2.DIV.LevDat D.host.E ℂ V.rank) (g0 : Formalism.L2.DIV.G0 L.Pg L.r)
    (F F' : GA D V → ℂ) : Prop :=
  ∀ κ, IsLevelLift V β L g0 κ → ∀ h, F' h = (levChi V β (flagL L) κ)⁻¹ * F (h * κ)
open Classical in

def actG0 (V : HSp D) (β : GL (Fin V.rank) (EAf D)) (L : Formalism.L2.DIV.LevDat D.host.E ℂ V.rank) (g0 : Formalism.L2.DIV.G0 L.Pg L.r)
    (F : GA D V → ℂ) : GA D V → ℂ :=
  if hk : ∃ κ, IsLevelLift V β L g0 κ then
    fun h => (levChi V β (flagL L) hk.choose)⁻¹ * F (h * hk.choose)
  else 0
def IsPLevel (V : HSp D) (β : GL (Fin V.rank) (EAf D)) (L : Formalism.L2.DIV.LevDat D.host.E ℂ V.rank) (P : Formalism.L2.DIV.LevelP L.Pg L.r ℂ)
    (F : GA D V → ℂ) : Prop :=
  HasType V β (flag1L L) F ∧ ∀ p : P.H, actG0 V β L p.1 F = fun h => ((P.chi p : ℂˣ) : ℂ) * F h
def eAct (V : HSp D) (β : GL (Fin V.rank) (EAf D)) (L : Formalism.L2.DIV.LevDat D.host.E ℂ V.rank)
    (e : Formalism.L2.DIV.G0 L.Pg L.r →₀ ℂ) (F : GA D V → ℂ) : GA D V → ℂ :=
  fun h => e.sum fun g c => c * actG0 V β L g F h
def IsMinf {p q : ℕ} (m : Measure (UpqT p q)) : Prop :=
  m.IsHaarMeasure ∧ OmegaDensity m (minfDensity (p + q))
def IsMeasLevW (V : HSp D) (K : Subgroup (GL (Fin V.rank) (EAf D)))
    (good : ∀ ρ : D.what₂.Tau, Measure (UpqT (V.sig (tauE D ρ)).1 (V.sig (tauE D ρ)).2) → Prop) (μ : Measure (GA D V)) : Prop :=
  μ.IsHaarMeasure ∧
  AllSome (IsInfFam (D := D)) fun θ =>
  AllSome (fun A : ∀ ρ : D.what₂.Tau, Matrix (Fin (V.sig (tauE D ρ)).1 ⊕ Fin (V.sig (tauE D ρ)).2) (Fin V.rank) ℂ =>
    ∀ ρ, (A ρ)ᴴ * Formalism.UG.Jpq (V.sig (tauE D ρ)).1 (V.sig (tauE D ρ)).2 * A ρ = gramAt D V ρ) fun A =>
  AllSome (fun m : ∀ ρ : D.what₂.Tau, Measure (UpqT (V.sig (tauE D ρ)).1 (V.sig (tauE D ρ)).2) => ∀ ρ, good ρ (m ρ)) fun m =>
  ∀ B : ∀ ρ : D.what₂.Tau, Set (UpqT (V.sig (tauE D ρ)).1 (V.sig (tauE D ρ)).2), (∀ ρ, MeasurableSet (B ρ)) →
    μ {h | finE V h ∈ K ∧
        ∀ ρ, ∃ b ∈ B ρ, UpqT.mat b * A ρ = A ρ * infMat D.sp.cm.sig V.gram (θ ρ) h} = ∏ ρ, m ρ (B ρ)
def IsMeasLev (V : HSp D) (K : Subgroup (GL (Fin V.rank) (EAf D))) (μ : Measure (GA D V)) : Prop :=
  IsMeasLevW V K (fun _ m => IsMinf m) μ
def IsMeasLevDef (V : HSp D) (K : Subgroup (GL (Fin V.rank) (EAf D))) (μ : Measure (GA D V)) : Prop :=
  IsMeasLevW V K (fun _ m => m.IsHaarMeasure ∧ IsProbabilityMeasure m) μ
def IsMeasFD (V : HSp D) (K : Subgroup (GL (Fin V.rank) (EAf D))) (μ : Measure (GA D V)) (𝓕 : Set (GA D V)) : Prop :=
  IsMeasLev V K μ ∧ IsFundamentalDomain (GQ V) 𝓕 μ
def IsL2Pairing (V : HSp D) (K : Subgroup (GL (Fin V.rank) (EAf D))) (F1 F2 : GA D V → ℂ) (c : ℂ) : Prop :=
  AllSome (IsMeasLev V K) fun μ => AllSome (fun 𝓕 => IsFundamentalDomain (GQ V) 𝓕 μ) fun 𝓕 =>
    IntegrableOn (fun h => F1 h * star (F2 h)) 𝓕 μ ∧ ∫ h in 𝓕, F1 h * star (F2 h) ∂μ = c
def IsDefiniteL2Pairing (V : HSp D) (K : Subgroup (GL (Fin V.rank) (EAf D))) (F1 F2 : GA D V → ℂ) (c : ℂ) : Prop :=
  AllSome (IsMeasLevDef V K) fun μ => AllSome (fun 𝓕 => IsFundamentalDomain (GQ V) 𝓕 μ) fun 𝓕 =>
    IntegrableOn (fun h => F1 h * star (F2 h)) 𝓕 μ ∧ ∫ h in 𝓕, F1 h * star (F2 h) ∂μ = c
def clSum (V : HSp D) (K : Subgroup (GL (Fin V.rank) (EAf D))) (F1 F2 : GL (Fin V.rank) (EAf D) → ℂ) : ℂ :=
  ∑ᶠ c : Formalism.L2.DIV.Cl D.sp.cm V.gram K, ((Nat.card (Formalism.L2.DIV.Gam c) : ℂ))⁻¹ *
    (F1 ((Formalism.L2.DIV.rep c : Formalism.L2.DIV.UA D.sp.cm V.gram) : GL (Fin V.rank) (EAf D)) *
      star (F2 ((Formalism.L2.DIV.rep c : Formalism.L2.DIV.UA D.sp.cm V.gram) : GL (Fin V.rank) (EAf D))))
def ClassSumOK (V : HSp D) (K : Subgroup (GL (Fin V.rank) (EAf D))) : Prop :=
  Finite (Formalism.L2.DIV.Cl D.sp.cm V.gram K) ∧ ∀ c : Formalism.L2.DIV.Cl D.sp.cm V.gram K, Finite (Formalism.L2.DIV.Gam c)
section API
variable {V : HSp D} {β : GL (Fin V.rank) (EAf D)} {L : Formalism.L2.DIV.LevDat D.host.E ℂ V.rank}
end API
def toAfE (V : HSp D) (K : Subgroup (GL (Fin V.rank) (EAf D))) :
    Subgroup (GL (Fin V.rank) (Af D.host.F ⊗[D.host.F] D.host.E)) :=
  K.comap (Formalism.UG.bc (swapAE D))
def levCharAfE (V : HSp D) (β : GL (Fin V.rank) (EAf D)) (L : Formalism.L2.DIV.LevDat D.host.E ℂ V.rank) :
    toAfE V (Formalism.L2.DIV.lev D.sp.cm V.gram β L) →* ℂˣ :=
  (Formalism.L2.DIV.levChar D.sp.cm V.gram β L).comp
    ((Formalism.UG.bc (swapAE D)).subgroupComap (Formalism.L2.DIV.lev D.sp.cm V.gram β L))
def LiftsExist (V : HSp D) (β : GL (Fin V.rank) (EAf D)) (L : Formalism.L2.DIV.LevDat D.host.E ℂ V.rank) : Prop :=
  ∀ g0 : Formalism.L2.DIV.G0 L.Pg L.r, ∃ κ, IsLevelLift V β L g0 κ
end Formalism.IndefR.Lev
end



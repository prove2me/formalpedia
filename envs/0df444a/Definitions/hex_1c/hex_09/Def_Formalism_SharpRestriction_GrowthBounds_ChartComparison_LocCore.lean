-- Prove2me | Definitions.hex_1c.hex_09.Def_Formalism_SharpRestriction_GrowthBounds_ChartComparison_LocCore
-- name    : Formalism_SharpRestriction_GrowthBounds_ChartComparison_LocCore
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-04T01:21:19.905261+00:00
-- url     : https://prove2.me/theorems/1c09938e-218b-56ae-920f-5f8ecfb2388c
-- title:
--   Loc Core
-- statement:
--   Definitions and structural lemmas for Loc Core, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ChartComparison/LocCore.lean

import Definitions.hex_f8.hex_f8.Def_Formalism_SharpRestriction_GrowthBounds_ChartComparison_LocGoodLocJ
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.MainNotions.G.CmpJ
open Formalism.BasicNotions Formalism.MainNotions.G Formalism.L2.G Formalism.L2.G.Cmp Formalism.L2.Forms Formalism.UG NumberField IsDedekindDomain Matrix
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {X : Formalism.L2.Herm.Herm0 D} {u : D.what₂.Word} {w : D.what₂.places.Pl}
  {hg : GIdx D.host (D.mem u).A.T (D.what₂.places.resChar w)} {Fl : Fills (D.gat u w hg)} {Lv : Levels Fl} {i : ℕ}
  (hi : i + 1 ≤ D.R.m) {cmp : Type} [Fintype cmp] {em : cmp → Lv.compS i}
  {Lb : Submodule (𝓞 D.host.E) (Fin (D.sp.X (i + 1)).rank → D.host.E)}
  {Uloc : ∀ v : HeightOneSpectrum (𝓞 D.host.F),
    Subgroup (GL (Fin (D.sp.X (i + 1)).rank) (D.host.E ⊗[D.host.F] v.adicCompletion D.host.F))}
  {ψ : awayG D.sp.cm.sig (D.sp.X (i + 1)).gram Uloc (D.what₂.places.resChar w) →* (D.gat u w hg).Oˣ}
  {eps : UJ (D.sp.cm.sig : D.host.E →+* D.host.E) (D.sp.X (i + 1)).gram →* (D.gat u w hg).Oˣ}
  (t : GChartTie (X.g u w hg) Lv i em (D.sp.X (i + 1)).gram Lb Uloc ψ eps)
  (B : GL (Fin (D.sp.X (i + 1)).rank) D.host.E)
variable {T : ℕ} {bad : Set (HeightOneSpectrum (𝓞 D.host.F))}
  (S : StepLevel D.host.F D.host.E (sigD D) (gramN D (i + 1) hi) T D.R.f bad)
def SameUlocJ (Uloc : ∀ v : HeightOneSpectrum (𝓞 D.host.F),
    Subgroup (GL (Fin (D.sp.X (i + 1)).rank) (D.host.E ⊗[D.host.F] v.adicCompletion D.host.F))) : Prop :=
  ∀ v, S.Uloc v = (Uloc v).map (reGL (rankN D (i + 1) hi) _).toMonoidHom
set_option maxHeartbeats 2000000 in

def HypTJ : Prop :=
  ∀ (w' : HeightOneSpectrum (𝓞 D.host.F)) (h : ((D.what₂.places.resChar w : ℕ) : 𝓞 D.host.F) ∈ w'.asIdeal)
    (x : GL (Fin (D.sp.X (i + 1)).rank) (D.host.E ⊗[D.host.F] w'.adicCompletion D.host.F)),
    x ∈ UPts D.sp.cm.sig (D.sp.X (i + 1)).gram (w'.adicCompletion D.host.F) →
    (∀ a b, (((t.fr w' h)⁻¹ * bc ((RingHom.fst _ _).comp ((X.g u w hg).spl w' h).toRingHom) x * t.fr w' h :
      GL (Fin (D.sp.X (i + 1)).rank) _) : Matrix (Fin (D.sp.X (i + 1)).rank) (Fin (D.sp.X (i + 1)).rank) _) a b ∈
        w'.adicCompletionIntegers D.host.F) →
    (∀ a b, ((((t.fr w' h)⁻¹ * bc ((RingHom.fst _ _).comp ((X.g u w hg).spl w' h).toRingHom) x * t.fr w' h)⁻¹ :
      GL (Fin (D.sp.X (i + 1)).rank) _) : Matrix (Fin (D.sp.X (i + 1)).rank) (Fin (D.sp.X (i + 1)).rank) _) a b ∈
        w'.adicCompletionIntegers D.host.F) → x ∈ Uloc w'
def UnitCharacterChartCompatibility (e : D.what₂.LL →+* (D.gat u w hg).Kf)
    (ψ : awayG D.sp.cm.sig (D.sp.X (i + 1)).gram Uloc (D.what₂.places.resChar w) →* (D.gat u w hg).Oˣ) : Prop :=
  ∀ (a : awayG D.sp.cm.sig (D.sp.X (i + 1)).gram Uloc (D.what₂.places.resChar w)) (κ : S.U),
    (∀ v : HeightOneSpectrum (𝓞 D.host.F), ((D.what₂.places.resChar w : ℕ) : 𝓞 D.host.F) ∈ v.asIdeal →
      bc (prV (E := D.host.E) v) κ.1 = 1) →
    (∀ w' : HeightOneSpectrum (𝓞 D.host.F), ((D.what₂.places.resChar w : ℕ) : 𝓞 D.host.F) ∉ w'.asIdeal →
      bc (prV (E := D.host.E) w') κ.1 = bc (prV (E := D.host.E) w') (reGL (rankN D (i + 1) hi) _ a.1)) →
    ∃ r : D.what₂.LL, D.what₂.embLL r = (S.chi κ : ℂ) ∧
      algebraMap (D.gat u w hg).O (D.gat u w hg).Kf ((ψ a : (D.gat u w hg).Oˣ) : (D.gat u w hg).O) * e r = 1
section Asm
variable {C : ColumnChain D.R D.what₂.Tau (D.hcW u)} {A : ColumnsAtT D.R C} {P : PeriodMap D.R C}
  (M : MemberForms D.what₂.LL D.what₂.embLL D.what₂.places D.what₂.Tau (D.hcW u) C A P)
set_option maxHeartbeats 1000000 in

structure FormsIn (j : ℕ) (hj : j ≤ D.R.m) where
  T : ℕ
  bad : Set (HeightOneSpectrum (𝓞 D.host.F))
  eY : C.Y j ≃ Fr D j hj
  okW : D.what₂.places.Pl → Prop
  Ch : Type
  chOf : C.cls j → Ch
  lat : C.cls j → Submodule (𝓞 D.host.E) (Fin (D.R.N j) → D.host.E)
  K : ∀ β : Ch, LevelChart D T bad j hj (fun c : {c // chOf c = β} => C.stab j c.1) (fun c => lat c.1)
  val : ValuationCompatibleChart M eY okW chOf K
  tw : ∀ β, DetTw (K β).lev (embT D) (cTw D j)
set_option maxHeartbeats 1000000 in

structure LocIn (X : Formalism.L2.Herm.Herm0 D) (u : D.what₂.Word) (w : D.what₂.places.Pl)
    (hg : GIdx D.host (D.mem u).A.T (D.what₂.places.resChar w)) {Fl : Fills (D.gat u w hg)} (Lv : Levels Fl) (i : ℕ) (Ch : Type) where
  cmpt : Ch → Type
  [fin : ∀ β, Fintype (cmpt β)]
  eC : (Σ β, cmpt β) ≃ Lv.compS i
  Lb : Ch → Submodule (𝓞 D.host.E) (Fin (D.sp.X (i + 1)).rank → D.host.E)
  Uloc : Ch → ∀ v : HeightOneSpectrum (𝓞 D.host.F),
    Subgroup (GL (Fin (D.sp.X (i + 1)).rank) (D.host.E ⊗[D.host.F] v.adicCompletion D.host.F))
  ψ : ∀ β, awayG D.sp.cm.sig (D.sp.X (i + 1)).gram (Uloc β) (D.what₂.places.resChar w) →* (D.gat u w hg).Oˣ
  t : ∀ β, GChartTie (X.g u w hg) Lv i (fun a : cmpt β => eC ⟨β, a⟩) (D.sp.X (i + 1)).gram (Lb β) (Uloc β) (ψ β) 1
  B : GL (Fin (D.sp.X (i + 1)).rank) D.host.E
attribute [instance] LocIn.fin
variable {M}
set_option maxHeartbeats 2000000 in

def stepInOf (Fo : FormsIn M (i + 1) hi) (Lc : LocIn X u w hg Lv i Fo.Ch)
    (pos : (Σ v : Fin (Fl.Pj (i + 1)).nV, Fin ((Fl.Pj (i + 1)).n' v)) ≃ D.what₂.Tau) :
    StepIn M (i + 1) hi (gatJ Lv (i + 1)) where
  T := Fo.T
  bad := Fo.bad
  eY := Fo.eY
  okW := Fo.okW
  Ch := Fo.Ch
  chOf := Fo.chOf
  lat := Fo.lat
  K := Fo.K
  val := Fo.val
  tw := Fo.tw
  cmpt := Lc.cmpt
  fin := Lc.fin
  eC := Lc.eC
  loc := fun β => locJ hi (Lc.t β) Lc.B
  pos := pos
set_option maxHeartbeats 2000000 in

structure LocTies (Fo : FormsIn M (i + 1) hi) (Lc : LocIn X u w hg Lv i Fo.Ch)
    (pos : (Σ v : Fin (Fl.Pj (i + 1)).nV, Fin ((Fl.Pj (i + 1)).n' v)) ≃ D.what₂.Tau)
    (e : D.what₂.LL →+* (D.gat u w hg).Kf) (β : Fo.Ch) : Prop where

  frRat : FrRatJ (Lc.t β) Lc.B

  sameU : SameUlocJ hi (Fo.K β).lev (Lc.Uloc β)

  hypT : HypTJ (Lc.t β)

  bad_p : ∀ w' ∈ Fo.bad, ((D.what₂.places.resChar w : ℕ) : 𝓞 D.host.F) ∉ w'.asIdeal

  std : cT (sigD D : D.host.E →+* D.host.E) (reGL (rankN D (i + 1) hi) D.host.E Lc.B).1 * gramN D (i + 1) hi *
    (reGL (rankN D (i + 1) hi) D.host.E Lc.B).1 = 1

  pos_emb : ∀ v (s : Fin ((Fl.Pj (i + 1)).n' v)) (x : D.host.E),
    e (tEL D (pos ⟨v, s⟩) (if Even s.val then x else sigD D x)) =
      (Fl.Pj (i + 1)).ι v (((Fl.Pj (i + 1)).σ v ^ s.val) ((locJ hi (Lc.t β) Lc.B).iw v x))

  wt : WtTie (Fl.Pj (i + 1)) (locJ hi (Lc.t β) Lc.B).rk pos (M.lam (i + 1))

  psi : UnitCharacterChartCompatibility hi (Fo.K β).lev e (Lc.ψ β)

  chiRat : ChiRatAll (Fo.K β).lev D.what₂.embLL
  chRat : ∀ cl, ∃ r : D.what₂.LL, D.what₂.embLL r = ((Fo.tw β).ch ((Fo.K β).y cl) : ℂ)
end Asm
end Formalism.MainNotions.G.CmpJ
end



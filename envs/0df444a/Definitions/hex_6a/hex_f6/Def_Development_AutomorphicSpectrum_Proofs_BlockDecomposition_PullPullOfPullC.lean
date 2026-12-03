-- Prove2me | Definitions.hex_6a.hex_f6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PullPullOfPullC
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PullPullOfPullC
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-02T20:37:45.580497+00:00
-- url     : https://prove2.me/theorems/6af60b0d-f0f1-5355-8a14-68d66fd03b9c
-- title:
--   Pull Pull Of Pull C
-- statement:
--   Definitions and structural lemmas for Pull Pull Of Pull C, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/PullPullOfPullC.lean

import Mathlib
import Definitions.hex_21.hex_10.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_KummerCupProducts_EtaleComparisonMapOfFacts
import Definitions.hex_64.hex_a9.Def_BuildAid_D3
import Theorems.hex_e6.hex_c3.Thm_P2M_UpperTheory_Reformulated_B_Yhc2_le_span_singleton_of_forall_mem_eq__73902d423e3a

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedVariables false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GroundTheory.PAdicHodge CrystallineSemistableComparison CrystallineSemistableComparison.CH CrystallineSemistableComparison.E GlobalTheory.EtC
namespace GlobalTheory.CompanionTheory.FEquiProof
variable {l : ℕ} [Fact l.Prime] {K : IntermediateField ℚ_[l] (PadicAlgCl l)}
theorem lcRes_sq {q : ℕ} {A B C D : Scheme.{0}} {a : A ⟶ B} {b : B ⟶ D} {c : A ⟶ C} {d : C ⟶ D} (e : a ≫ b = c ≫ d)
    (x : LocallyConstant D (ZMod q)) : lcRes q a (lcRes q b x) = lcRes q c (lcRes q d x) := by
  ext v
  have e' : b (a v) = d (c v) := by
    rw [← Scheme.Hom.comp_apply, e, Scheme.Hom.comp_apply]
  exact congrArg x e'
abbrev pM (H : RIn l) (r : Roots l) (M : Model l K) (n : ℕ) : Probe (El M.P) (l ^ n) :=
  probe H r (𝟭 (El M.P) ⋙ CategoryOfElements.π _) n
abbrev tM (M : Model l K) (σ : Gal(PadicAlgCl l/K)) : El M.P ⥤ El M.P :=
  elTw σ (pxTw M.p (okToOC l K) σ (galOC_okToOC σ))
def gM (H : RIn l) (r : Roots l) (M : Model l K) (σ : Gal(PadicAlgCl l/K)) (n : ℕ) (c : El M.P) :
    (pM H r M n).U c ⟶ (pM H r M n).U ((tM M σ).obj c) :=
  Spec.map (CommRingCat.ofHom (twUg σ c.1.obj))
theorem gM_sq (hT : TwUg) (H : RIn l) (r : Roots l) (M : Model l K) (σ : Gal(PadicAlgCl l/K)) (n : ℕ) {c c' : El M.P}
    (φ : c ⟶ c') : gM H r M σ n c' ≫ ((pM H r M n).S.map ((tM M σ).map φ)).unop =
      ((pM H r M n).S.map φ).unop ≫ gM H r M σ n c := by
  change Spec.map (CommRingCat.ofHom (twUg σ c'.1.obj)) ≫
      Spec.map (CommRingCat.ofHom (PAlg.mapUg (PAlg.twMap σ φ.1.hom))) =
    Spec.map (CommRingCat.ofHom (PAlg.mapUg φ.1.hom)) ≫ Spec.map (CommRingCat.ofHom (twUg σ c.1.obj))
  rw [← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp]
  exact congrArg (fun f => Spec.map (CommRingCat.ofHom f)) ((hT l K σ).1 _ _ φ.1.hom)
def twMor (hT : TwUg) (H : RIn l) (r : Roots l) (M : Model l K) (σ : Gal(PadicAlgCl l/K)) (n : ℕ) :
    Mor (pM H r M n).L (pM H r M n).L (RingHom.id ℤ) where
  G := tM M σ
  τ c := (lcRes (l ^ n) (gM H r M σ n c)).toAddMonoidHom.toIntLinearMap
  nat {c c'} φ x := by
    have e := gM_sq hT H r M σ n φ
    change lcRes (l ^ n) (gM H r M σ n c') (lcRes (l ^ n) ((pM H r M n).S.map ((tM M σ).map φ)).unop x) =
      lcRes (l ^ n) ((pM H r M n).S.map φ).unop (lcRes (l ^ n) (gM H r M σ n c) x)
    exact lcRes_sq e x
def lM (hN : LcNat) (H : RIn l) (r : Roots l) (M : Model l K) (n : ℕ) :
    Mor (pM H r M n).L (modF (AcrEl M.P n)) (Int.castRingHom (Acris l)) :=
  lcMor hN H r (𝟭 (El M.P) ⋙ CategoryOfElements.π _) n
abbrev gaM (M : Model l K) (σ : Gal(PadicAlgCl l/K)) (n : ℕ) : Mor (modF (AcrEl M.P n)) (modF (AcrEl M.P n)) (ACris.galCris σ) :=
  galMor σ (pxTw M.p (okToOC l K) σ (galOC_okToOC σ)) n
end GlobalTheory.CompanionTheory.FEquiProof



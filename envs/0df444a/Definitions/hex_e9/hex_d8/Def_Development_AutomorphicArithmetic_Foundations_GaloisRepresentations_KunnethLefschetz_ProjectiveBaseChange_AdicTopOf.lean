-- Prove2me | Definitions.hex_e9.hex_d8.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_KunnethLefschetz_ProjectiveBaseChange_AdicTopOf
-- name    : Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_KunnethLefschetz_ProjectiveBaseChange_AdicTopOf
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-02T10:37:24.481788+00:00
-- url     : https://prove2.me/theorems/e9d8ef6b-ad34-563f-8c4e-edf965cef165
-- title:
--   Adic Top Of
-- statement:
--   Definitions and structural lemmas for Adic Top Of, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/KunnethLefschetz/ProjectiveBaseChange/AdicTopOf.lean

import Definitions.hex_ff.hex_7d.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_KunnethLefschetz_BasisOne
import Definitions.hex_a2.hex_7d.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_EtProps
import Definitions.hex_da.hex_a3.Def_Development_EtaleCohomology_EtaleTrace_FrobTraceOf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.EtC LateralTheory.EtaleTrace CrystallineSemistableComparison ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped TensorProduct DirectSum
namespace UpperTheory.Gal.KunnethLefschetz
structure Gens (l : ℕ) [Fact l.Prime] {X : Scheme.{0}} {r : ℕ} {Y : Fin r → Scheme.{0}} (j : ∀ s, Y s ⟶ X) {w : ℤ}
    (g : Fin r → V l X w) : Prop where
  ne : ∀ s, pb l (j s) w (g s) ≠ 0
  line : ∀ s (v : V l (Y s) w), ∃ z : ℚ_[l], v = z • pb l (j s) w (g s)
  off : ∀ s t, s ≠ t → pb l (j t) w (g s) = 0
def ProjBC : Prop := (∀ (R R' : Type) [CommRing R] [CommRing R'] (φ : R →+* R') {X : Scheme.{0}} (p : X ⟶ Spec (CommRingCat.of R)),
  IsProjOver p → IsProjOver (pullback.snd p (Spec.map (CommRingCat.ofHom φ)))) ∧
  ∀ (R : Type) [CommRing R] {X : Scheme.{0}} (p : X ⟶ Spec (CommRingCat.of R)), IsProjOver p → IsProper p
def SumCl : Prop := ∀ {X : Scheme.{0}} {r : ℕ} {Y : Fin r → Scheme.{0}} (j : ∀ s, Y s ⟶ X), IsSum j → ∀ s, IsClosedImmersion (j s)
def SumBC : Prop := ∀ {X' X : Scheme.{0}} {r : ℕ} {Y' Y : Fin r → Scheme.{0}} (j' : ∀ s, Y' s ⟶ X') (j : ∀ s, Y s ⟶ X) (f : X' ⟶ X)
  (u : ∀ s, Y' s ⟶ Y s), (∀ s, IsPullback (j' s) (u s) f (j s)) → IsSum j → IsSum j'
def GeomPb : Prop := ∀ (l : ℕ) [Fact l.Prime] (K : IntermediateField ℚ_[l] (PadicAlgCl l)) (M N : Model l K) (u : M.X ⟶ N.X)
  (hu : u ≫ N.p = M.p), IsPullback (GlobalTheory.Et.geomMap (PadicAlgCl l) M.q (Model.genMap u hu) (Model.genMap_q u hu))
    (pullback.fst _ _ ≫ pullback.fst _ _) (pullback.fst _ _ ≫ pullback.fst _ _) u
def SumHl : Prop := InSum → ∀ (l : ℕ) [Fact l.Prime] {X : Scheme.{0}} {r : ℕ} {Y : Fin r → Scheme.{0}} (j : ∀ s, Y s ⟶ X), IsSum j →
  ∀ n : ℤ, Function.Bijective fun (x : Hl l (sch.obj X) n 0) (s : Fin r) => pullHl l (sch.map (j s)) n 0 x
def PiBC : Prop := ∀ (l : ℕ) [Fact l.Prime] (r : ℕ) (A : Type 1) (B : Fin r → Type 1) [AddCommGroup A] [Module ℤ_[l] A]
  [∀ s, AddCommGroup (B s)] [∀ s, Module ℤ_[l] (B s)] (f : ∀ s, A →ₗ[ℤ_[l]] B s), (Function.Bijective fun (x : A) s => f s x) →
  Function.Bijective fun (x : ℚ_[l] ⊗[ℤ_[l]] A) s => (f s).baseChange ℚ_[l] x
def DualSum : Prop := ∀ (l : ℕ) [Fact l.Prime], Ring l → ∀ {X : Scheme.{0}} {r : ℕ} {Y : Fin r → Scheme.{0}} (j : ∀ s, Y s ⟶ X) (d : ℕ),
  (∀ n : ℤ, Function.Bijective fun (x : V l X n) (s : Fin r) => pb l (j s) n x) → (∀ s, Dual l d (Y s)) →
  ∀ (a b w : ℤ) (h : a + b = w), w = 2 * d → ∃ g : Fin r → V l X w, Gens l j g ∧ Submodule.span ℚ_[l] (Set.range g) = ⊤ ∧
    Submodule.span ℚ_[l] {f : Module.Dual ℚ_[l] (V l X a) | ∃ (s : Fin r) (y : V l X b), ∀ x, cupV l X h x y = f x • g s} = ⊤
def Perm : Prop := ∀ (l : ℕ) [Fact l.Prime] {X : Scheme.{0}} {r : ℕ} {Y : Fin r → Scheme.{0}} (j : ∀ s, Y s ⟶ X) (w : ℤ),
  (Function.Injective fun (x : V l X w) (s : Fin r) => pb l (j s) w x) → ∀ g : Fin r → V l X w, Gens l j g →
  ∀ (φ : X ⟶ X) (π : Equiv.Perm (Fin r)) (θ : ∀ s, Y s ≅ Y (π s)), (∀ s, j s ≫ φ = (θ s).hom ≫ j (π s)) →
  ∀ s, ∃ z : ℚ_[l], z ≠ 0 ∧ pb l φ w (g (π s)) = z • g s
def IntFun : Prop := A11 → ∀ (l : ℕ) [Fact l.Prime] (K : IntermediateField ℚ_[l] (PadicAlgCl l)) (M : Model l K), Ring l →
  ∀ (i j r : ℕ) (g : Fin r → M.V (i + j)) (h : (i : ℤ) + (j : ℤ) = ((i + j : ℕ) : ℤ)),
  Submodule.span ℚ_[l] {f : Module.Dual ℚ_[l] (V l (GlobalTheory.Et.geom (PadicAlgCl l) M.q) i) | ∃ (s : Fin r)
    (y : V l (GlobalTheory.Et.geom (PadicAlgCl l) M.q) j), ∀ x, cupV l _ h x y =
      f x • (show V l (GlobalTheory.Et.geom (PadicAlgCl l) M.q) ((i + j : ℕ) : ℤ) from g s)} = ⊤ →
  Submodule.span ℚ_[l] {f : Module.Dual ℚ_[l] (M.V i) | ∃ (s : Fin r) (y : M.T j),
    ∀ x : M.T i, ∃ z, M.CupT x y z ∧ M.toV (i + j) z = f (M.toV i x) • g s} = ⊤
def CupEx : Prop := A11 → ∀ (l : ℕ) [Fact l.Prime] (K : IntermediateField ℚ_[l] (PadicAlgCl l)) (M : Model l K) {i j : ℕ}
  (x : M.T i) (y : M.T j), ∃ z, M.CupT x y z
def AdicTop : Prop := In → QDual → InSum → ∀ (l : ℕ) [Fact l.Prime] (K : IntermediateField ℚ_[l] (PadicAlgCl l))
  (G : Model l K → Prop), (∀ M, G M → M.Good) → CompM G → (∀ M, G M → ∀ d, M.Conn d → M.Geo) → EtSide G
section
variable (h1 : ProjBC) (h2 : SumCl) (h5 : SumHl) (h6 : PiBC) (hQ : QDual) (hS : InSum)
  {l : ℕ} [Fact l.Prime] {K : IntermediateField ℚ_[l] (PadicAlgCl l)}
end
end UpperTheory.Gal.KunnethLefschetz



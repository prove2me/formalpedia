-- Prove2me | Definitions.hex_71.hex_89.Def_Development_AbelianVarietyTheory_Statements_TorsionEndomorphisms_EndDeterminedOnTorsion
-- name    : Development_AbelianVarietyTheory_Statements_TorsionEndomorphisms_EndDeterminedOnTorsion
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-28T04:20:18.072105+00:00
-- url     : https://prove2.me/theorems/718970bf-8be1-407e-8ee6-9063bd823675
-- title:
--   End Determined On Torsion
-- statement:
--   Definitions and structural lemmas for End Determined On Torsion, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Statements/TorsionEndomorphisms/EndDeterminedOnTorsion.lean

import Mathlib
import Definitions.hex_78.hex_a1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GlobalSectionsRankAlgClosed
import Definitions.hex_f6.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_RosatiAdj
import Definitions.hex_e4.hex_05.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_Theta1
import Definitions.hex_06.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_PolBaseChangeOfRelAmpleLocal
import Definitions.hex_7f.hex_70.Def_Development_AbelianVarietyTheory_Statements_TorsionEndomorphisms_ExistsGeneratorOfIsField
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi
attribute [local instance] Over.cartesianMonoidalCategory
namespace GlobalTheory
def levelBasis {S : Scheme.{0}} {P : PolAV S} {M : ℕ} {ze : Γ(S, ⊤)ˣ} (lev : Level P M ze) {g : ℕ}
    (hg : P.g = g) (i : Fin (2 * g)) : baseOver S ⟶ P.A :=
  lev.pt (Fin.cast (congrArg (2 * ·) hg.symm) i)
def levelPoint {S : Scheme.{0}} {P : PolAV S} {M : ℕ} {ze : Γ(S, ⊤)ˣ} (lev : Level P M ze) {g : ℕ}
    (hg : P.g = g) (a : Fin (2 * g) → ZMod M) : baseOver S ⟶ P.A :=
  lev.toPt fun i => a (Fin.cast (congrArg (2 * ·) hg) i)
def IsPolIso {S : Scheme.{0}} (P P' : PolAV S) (φ : P.A ≅ P'.A) : Prop :=
  IsMonHom φ.hom ∧ ∃ t : LB.Iso (P'.L.pull φ.hom.left) P.L, t.IsGen
def ThetaPtDeterminesSt : Prop :=
  ∀ (g n k j N N' : ℕ), n.Prime → Odd n → 2 ≤ k → N = (n ^ k) ^ 2 → N' = n ^ j * N →
    N ^ g * g.factorial < N' →
    ∀ (K : Type) [Field K] [IsAlgClosed K], (n : K) ≠ 0 →
    ∀ (P P' : PolAV (Spec (CommRingCat.of K))) (hg : P.g = g) (hg' : P'.g = g)
      (ze : Γ(Spec (CommRingCat.of K), ⊤)ˣ) (lev : Level P (N' ^ 2) ze) (lev' : Level P' (N' ^ 2) ze)
      (v : (Fin (2 * g) → ZMod (N' ^ 2)) → Γ((baseOver (Spec (CommRingCat.of K))).left, ⊤)),
      IsThetaPt P N' (levelPoint lev hg) v → IsThetaPt P' N' (levelPoint lev' hg') v →
      ∃ φ : P.A ≅ P'.A, IsPolIso P P' φ ∧ ∀ i, levelBasis lev hg i ≫ φ.hom = levelBasis lev' hg' i
def StarNormLE {O : Type} [Ring O] [StarRing O] (a : O) (c : ℕ) : Prop :=
  ∃ (m r : ℕ) (b : Fin r → O), 1 ≤ m ∧
    star ((m : O) * a) * ((m : O) * a) + ∑ i, star (b i) * b i = (c : O)
def EndDeterminedOnTorsionSt : Prop :=
  ∀ (g c M : ℕ), 4 ^ g * g.factorial * (2 * c) < M ^ 2 →
    ∀ (K : Type) [Field K] [IsAlgClosed K], (M : K) ≠ 0 →
    ∀ (P P' : PolAV (Spec (CommRingCat.of K))), P.g = g → P'.g = g →
    ∀ (φ : P.A ≅ P'.A), IsPolIso P P' φ →
    ∀ (O : Type) [Ring O] [StarRing O] (ρ : P.OAct O) (ρ' : P'.OAct O) (a : O), StarNormLE a c →
      (∀ x : baseOver (Spec (CommRingCat.of K)) ⟶ P.A, x ^ M = 1 →
        x ≫ ρ.act a ≫ φ.hom = x ≫ φ.hom ≫ ρ'.act a) →
      ρ.act a ≫ φ.hom = φ.hom ≫ ρ'.act a
namespace ThetaPtDet
open scoped CategoryTheory.Obj
section One
variable {X Y Z : Scheme.{0}} {L : LB X} {K K' : Type} [Fintype K] [Fintype K'] {φ : K → (Y ⟶ X)} {ε : K → ℤ}
  {φ' : K' → (Y ⟶ X)} {ε' : K' → ℤ} {t : LB.Gen (LB.LinComb L φ ε)} {t' : LB.Gen (LB.LinComb L φ' ε')}
end One
section Zero
open Inh InhVV
variable (S : Scheme.{0})
def zeroLevel (M : ℕ) (ze : Γ(S, ⊤)ˣ) (h : IsPrimitiveRoot ze M) : Level (zeroPolAV S) M ze where
  pt := fun i => Fin.elim0 i
  prim := h
  torsion := fun i => Fin.elim0 i
  indep := fun _ _ _ _ _ _ _ => funext fun i => Fin.elim0 i
  span := fun _ _ _ _ _ _ => ⟨fun i => Fin.elim0 i, toUnit_unique _ _⟩
  pairing := fun i => Fin.elim0 i
end Zero
section AnyDimension
end AnyDimension
end ThetaPtDet
end GlobalTheory



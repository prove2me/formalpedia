-- Prove2me | Definitions.hex_ad.hex_05.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_ArchimedeanH0Cards_ObstructionBoundFromDuality
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_ArchimedeanH0Cards_ObstructionBoundFromDuality
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-05T22:33:27.133702+00:00
-- url     : https://prove2.me/theorems/ad05363c-5075-5205-a383-4dc0ce8ab178
-- title:
--   Obstruction Bound From Duality
-- statement:
--   Definitions and structural lemmas for Obstruction Bound From Duality, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/PatchingModules/ArchimedeanH0Cards/ObstructionBoundFromDuality.lean

import Definitions.hex_c5.hex_7c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_ArchimedeanH0Cards_PushforwardPreservesSelmerCocycles
import Definitions.hex_a1.hex_d5.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_DegreeCountCohomology_IsDualPair
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_e5.hex_32.Thm_UpperTheory_V_ThmBab_a

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Filter ReciprocityTheory.Gal UpperTheory.V.W
namespace UpperTheory.V.Pa.B2
variable {l : ℕ} [Fact l.Prime] {L : Loc} {G G0 : Glob l L} (h : G.Hom G0) {n : ℕ} (x : NP G0.frame n)
  (X : Type) [CommRing X] [Algebra x.A X]
structure IsOd (D : Dat x.A (plOf G)) where
  e : D.M.X ≃ₗ[x.A] Od x.A X n x.a
  act : ∀ (g : G.G₀) m, (e (D.M.ρ g m) : Matrix (Fin n) (Fin n) X) = x.ρX X (h.p₀ g) * e m * x.ρX X (h.p₀ g⁻¹)
  actc : ∀ m, (e (D.M.ρ G.c m) : Matrix (Fin n) (Fin n) X) = -(e m : Matrix (Fin n) (Fin n) X)ᵀ
  kerV : ∀ v m, D.π (.inl v) m = 0 ↔ ∀ i j, j < i → (x.wiX X v * (e m : Matrix (Fin n) (Fin n) X) * x.wX X v) i j = 0
  kerU : ∀ u, Function.Injective (D.π (.inr u))
variable {h x X} {X' : Type} [CommRing X'] [Algebra x.A X'] {D D' : Dat x.A (plOf G)}
def Induced (o : IsOd h x X D) (o' : IsOd h x X' D') (u : X →ₗ[x.A] X') (f : D.Hom D') : Prop :=
  ∀ m, (o'.e (f.f m) : Matrix (Fin n) (Fin n) X') = (o.e m : Matrix (Fin n) (Fin n) X).map u
def ObstructionBoundFromDuality : Prop :=
  ∀ (l : ℕ) [Fact l.Prime] (L : Loc) (G0 : Glob l L) (T : TWGrp G0) (n : ℕ) (x : NP G0.frame n) (k : Kap x)
    (al : Fin T.q → Fin n → x.A) (d : ℕ), l ≠ 2 → (∃ dv, CohAx G0 d dv) → (∀ N, ∃ dv, CohAx (T.GN N) d dv) →
    (∀ g : G0.G₀, (g : G0.Γ) ∈ PL l T.H.toSubgroup → x.ρ g = 1) → T.Eig x al → T.B2 k
end UpperTheory.V.Pa.B2



-- Prove2me | Definitions.hex_bf.hex_af.Def_Formalism_SharpRestriction_GrowthBounds_IntegralWeylLatticeSpan_WeylLatticeDescentOfIntegralModels
-- name    : Formalism_SharpRestriction_GrowthBounds_IntegralWeylLatticeSpan_WeylLatticeDescentOfIntegralModels
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-03T18:45:53.549166+00:00
-- url     : https://prove2.me/theorems/bfafb5f7-079c-5885-a7bd-b85c6e798090
-- title:
--   Weyl Lattice Descent Of Integral Models
-- statement:
--   Definitions and structural lemmas for Weyl Lattice Descent Of Integral Models, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/IntegralWeylLatticeSpan/WeylLatticeDescentOfIntegralModels.lean

import Definitions.hex_51.hex_62.Def_Formalism_SharpRestriction_GrowthBounds_IntegralWeylLatticeSpan_RowActWeylMemDescentLattice
import Definitions.hex_69.hex_a4.Def_Formalism_SharpRestriction_GrowthBounds_IntegralWeylLatticeSpan_CoreDesc
import Definitions.hex_f9.hex_07.Def_Formalism_LocalToGlobal_GroupLattices_TiedFamilies_IsUnitDetBlockPreimage
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Matrix Formalism.GradedWeylDivisibility Formalism.MainNotions.G Formalism.BasicNotions Formalism.L2.Forms
noncomputable section
namespace Formalism.L2.G.RelativeIndexFlags.Core
open Formalism.L2.G.Cmp Formalism.L2.G.RelativeIndexFlags
def OddId {m : ℕ} (lam : Fin (m + 1) → ℤ) (ft f : MvPolynomial (Fin (m + 1) × Fin (m + 1)) ℤ) : Prop :=
  ∀ z : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ, IsUnit z.det →
    z.det ^ lam (Fin.last m) * eval (fun x => z x.1 x.2) (map (Int.castRingHom ℂ) ft) =
      (revCol (z⁻¹)ᵀ).det ^ lamStar lam (Fin.last m) *
        eval (fun x => revCol (z⁻¹)ᵀ x.1 x.2) (map (Int.castRingHom ℂ) f)
section Ev
variable {p : ℕ} {O Kf : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field Kf] [Algebra O Kf]
  (P : Places p O Kf) {Tau : Type} [Fintype Tau] {LL : Type} [Field LL]
  (pos : (Σ v : Fin P.nV, Fin (P.n' v)) ≃ Tau) (lam : Tau → DomWeight (P.m + 1))
  (M N : Tau → GL (Fin (P.m + 1)) LL) (embLL : LL →+* ℂ)
abbrev mcOf {k : ℕ} (M : Tau → GL (Fin k) LL) (embLL : LL →+* ℂ) : Tau → Matrix (Fin k) (Fin k) ℂ :=
  fun τ => (M τ : Matrix (Fin k) (Fin k) LL).map embLL
abbrev kcOf {k : ℕ} (M N : Tau → GL (Fin k) LL) (embLL : LL →+* ℂ) : Tau → Matrix (Fin k) (Fin k) ℂ :=
  fun τ => (((N τ)⁻¹ * M τ : GL (Fin k) LL) : Matrix (Fin k) (Fin k) LL).map embLL
def BlockRealisation (x : Σ v : Fin P.nV, Fin (P.n' v)) (f ft : MvPolynomial (Fin (P.m + 1) × Fin (P.m + 1)) ℤ) : Prop :=
  ∀ y : Tau → Matrix (Fin (P.m + 1)) (Fin (P.m + 1)) ℂ, (∀ τ, IsUnit (y τ).det) →
    (zAt P rfl pos (mcOf M embLL) y x.1 x.2).det ^ (eAt P x.1 x.2) *
        eval (fun a => zAt P rfl pos (mcOf M embLL) y x.1 x.2 a.1 a.2) (map embLL (bl P rfl pos N x.1 x.2 f)) =
      (kcOf M N embLL (pos x) * y (pos x)).det ^ (lam (pos x)).detShift *
        eval (fun a => (kcOf M N embLL (pos x) * y (pos x)) a.1 a.2) (map (Int.castRingHom ℂ) ft)
end Ev
end Formalism.L2.G.RelativeIndexFlags.Core
namespace Formalism.L2.G.RelativeIndexFlags
open Formalism.L2.G.Cmp Formalism.L2.G.RelativeIndexFlags.Core
end Formalism.L2.G.RelativeIndexFlags



-- Prove2me | Definitions.hex_31.hex_31.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_SameOffRefl
-- name    : Development_AbelianVarietyTheory_Definitions_GaloisGeometry_SameOffRefl
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-04T06:15:05.982625+00:00
-- url     : https://prove2.me/theorems/31317750-2d46-50b5-86e3-3caa740c71eb
-- title:
--   Same Off Refl
-- statement:
--   Definitions and structural lemmas for Same Off Refl, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/GaloisGeometry/SameOffRefl.lean

import Mathlib
import Definitions.hex_3e.hex_d3.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_LocSpBot
import Definitions.hex_d1.hex_03.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_DetOfColSpanEq
import Definitions.hex_1e.hex_6b.Def_Formalism_LocalToGlobal_PairingIndexBounds_OrthogonalChartLevels_PtStep0
import Definitions.hex_18.hex_18.Def_Formalism_LocalToGlobal_Divisibility_Tuples
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.TwV.Xc
open NumberField IsDedekindDomain Formalism.MainNotions.G Formalism.L2.G.Cmp Formalism.L2.Forms Formalism.UG Formalism.L2.DIV Formalism.L2.G.Pend Formalism.L2.PairingIndexBounds.F
open scoped TensorProduct
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {n p : ℕ} {G : GAtP p}
def phiA (A : LocAt F E n G) (v : Fin G.P.nV) : AfE F E →+* G.P.Qq v :=
  ((A.eQ v).symm : (A.pl v).1.adicCompletion F →+* G.P.Qq v).comp ((A.ph v).comp (prV (E := E) (A.pl v).1))
def ordA (A : LocAt F E n G) (v : Fin G.P.nV) (x : (AfE F E)ˣ) : ℤ := ordP (G.P.W v) p (phiA A v (x : AfE F E))
def OneOff (w : HeightOneSpectrum (𝓞 F)) (x : (AfE F E)ˣ) : Prop :=
  ∀ w' : HeightOneSpectrum (𝓞 F), w' ≠ w → prV (E := E) w' (x : AfE F E) = 1
def SameOff (w : HeightOneSpectrum (𝓞 F)) {N : ℕ} (x y : GL (Fin N) (AfE F E)) : Prop :=
  ∀ w' : HeightOneSpectrum (𝓞 F), w' ≠ w → bc (prV (E := E) w') x = bc (prV (E := E) w') y
def PrimeOf (p : ℕ) (W : Type) {Q : Type} [CommRing W] [Field Q] [Algebra W Q] (ρ : E →+* Q) (P : HeightOneSpectrum (𝓞 E)) : Prop :=
  ∀ x : 𝓞 E, ∃ y : W, ρ x = algebraMap W Q y ∧ (x ∈ P.asIdeal ↔ (p : W) ∣ y)
def eMat {a N : ℕ} (hr : a = N) (σ : E →+* E) (J : Matrix (Fin N) (Fin N) E) (γ : GL (Fin N) E) : Matrix (Fin a) (Fin a) E :=
  (LinearMap.toMatrix' (stdG σ J γ).toLinearMap).submatrix (finCongr hr) (finCongr hr)
end GlobalTheory.TwV.Xc
end



-- Prove2me | Definitions.hex_53.hex_72.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_Side
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_Side
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T21:16:45.189856+00:00
-- url     : https://prove2.me/theorems/53720ee5-006c-5238-890c-df881e7d4d55
-- title:
--   Side
-- statement:
--   Definitions and structural lemmas for Side, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/Side.lean

import Mathlib
import Definitions.hex_92.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SpecializationMapCompUniversalSection
import Theorems.hex_b2.hex_c6.Thm_GlobalTheory_IsoDesc_Eqns_ker

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.L2.Pj GlobalTheory.CxPts GlobalTheory.Toroidal GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.ShFam.GalCarry
set_option autoImplicit false
namespace GlobalTheory.ShFam.GalCarry.Corr
def Side {F : Type} [Field F] {I I' : Type} (Y : I → Var F) (Y' : I' → Var F)
    (Rel : ∀ (K : Type) [Field K] (i : I) (i' : I'), (Sp K ⟶ (Y i).X) → (Sp K ⟶ (Y' i').X) → Prop) : Prop :=
  (∀ (K : Type) [Field K] i i' p p', Rel K i i' p p' → p' ≫ (Y' i').str = p ≫ (Y i).str) ∧
  (∀ (K K' : Type) [Field K] [Field K'] (ν : K →+* K') i i' p p', Rel K i i' p p' →
      Rel K' i i' (spMap ν ≫ p) (spMap ν ≫ p')) ∧
  (∀ (K : Type) [Field K] [IsAlgClosed K] i p, ∃! q : Σ i', (Sp K ⟶ (Y' i').X), Rel K i q.1 p q.2) ∧
  (∀ (V : Type) [CommRing V] [IsDomain V] [ValuationRing V] (L : Type) [Field L] (ν : V →+* L) (k : Type) [Field k]
      (r : V →+* k) i i' (q : Sp V ⟶ (Y i).X) (q' : Sp V ⟶ (Y' i').X), Function.Injective ν →
      RingHom.ker r = IsLocalRing.maximalIdeal V → Rel L i i' (spMap ν ≫ q) (spMap ν ≫ q') →
      Rel k i i' (spMap r ≫ q) (spMap r ≫ q'))
end GlobalTheory.ShFam.GalCarry.Corr



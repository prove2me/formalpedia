-- Prove2me | Definitions.hex_55.hex_60.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_CellGeo
-- name    : Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_CellGeo
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-28T07:10:34.33916+00:00
-- url     : https://prove2.me/theorems/55607587-e5e7-4a15-a78a-9854689f63b5
-- title:
--   Cell Geo
-- statement:
--   Definitions and structural lemmas for Cell Geo, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BruhatCellsKronecker/CellGeo.lean

import Definitions.hex_bf.hex_d9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_CellDef
import Definitions.hex_ec.hex_f3.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LatticeGluingRadicals
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.MainNotions.BridgeLemma
open Formalism.MainNotions.S Formalism.BasicNotions Matrix
section Abs
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E}
variable {ι : Type} [Fintype ι] [DecidableEq ι]
def geoGram (v : ι → S.V) : Matrix ι ι E := fun i k => S.hT (v i) (v k)
def geoC (v : ι → S.V) (i : ι) : S.V →ₗ[E] E := ∑ k, ((geoGram v)⁻¹ i k) • S.hT (v k)
def geoY (v w : ι → S.V) : S.V →ₗ[E] S.V := ∑ i, (geoC v i).smulRight (w i)
end Abs
section Flag
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ} {T : E}
variable {j : ℕ} (hj : j ≤ r + 1)
end Flag
section Pair
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ} {T T' : E} {j : ℕ}
def geoImg (F : FlagG S r T) (hj : j ≤ r + 1) (A : Matrix (Fin j) (Fin j) E) (a : Fin j) : S.V :=
  ∑ b, A b a • F.fvec (Fin.castLE hj b)
def geoV (F : FlagG S r T) (F' : FlagG S r T') (hj : j ≤ r + 1) : Fin j ⊕ Fin j → S.V :=
  Sum.elim (fun a => F.fvec (Fin.castLE hj a)) (fun a => F'.fvec (Fin.castLE hj a))
def geoW (F : FlagG S r T) (F' : FlagG S r T') (hj : j ≤ r + 1) (A A' : Matrix (Fin j) (Fin j) E) :
    Fin j ⊕ Fin j → S.V :=
  Sum.elim (geoImg F hj A) (geoImg F' hj A')
def GeoDec (F : FlagG S r T) (F' : FlagG S r T') (hj : j ≤ r + 1) (A A' : Matrix (Fin j) (Fin j) E)
    (Y : S.V →ₗ[E] S.V) : Prop :=
  ∀ y : S.V, ∃ α β : Fin j → E,
    Y y = ∑ a, α a • geoImg F hj A a + ∑ a, β a • geoImg F' hj A' a ∧
    (∀ a, S.hT (F.fvec (Fin.castLE hj a)) y =
      ∑ c, S.hT (F.fvec (Fin.castLE hj a)) (F.fvec (Fin.castLE hj c)) * α c +
        ∑ c, S.hT (F.fvec (Fin.castLE hj a)) (F'.fvec (Fin.castLE hj c)) * β c) ∧
    (∀ a, S.hT (F'.fvec (Fin.castLE hj a)) y =
      ∑ c, S.hT (F'.fvec (Fin.castLE hj a)) (F'.fvec (Fin.castLE hj c)) * β c +
        ∑ c, S.hT (F'.fvec (Fin.castLE hj a)) (F.fvec (Fin.castLE hj c)) * α c)
end Pair
section Main
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ} {T T' : E} {j : ℕ}
end Main
end Formalism.MainNotions.BridgeLemma
end



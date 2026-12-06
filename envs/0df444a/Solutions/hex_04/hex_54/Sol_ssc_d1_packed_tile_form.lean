-- Prove2me | solution 1 for ssc_d1_packed_tile_form
-- status  : ACCEPTED   (prove)
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:58:09.275008+00:00
-- url     : https://prove2.me/submissions/ab4f4182-a772-4c58-91fc-8463bcaaeb8c

import Definitions.hex_1a.hex_ff.Def_SscPackedKernel
import Definitions.hex_86.hex_3d.Def_SscSampleValue
import Theorems.hex_3f.hex_a6.Thm_ssc_d1_packed_kernel
import Theorems.hex_8c.hex_80.Thm_ssc_d1_integral_port
import Theorems.hex_f9.hex_28.Thm_ssc_d1_crossing_form
import Mathlib.Tactic.Linarith


theorem solution {R K : Type} [CommRing R] [DecidableEq K] (hom : Ssc.D1.dyadicIntegers →+* R)
    {a n m : ℕ} (place : Fin n → K × Fin (2^a)) (injective : Function.Injective place)
    (shift : Ssc.D1.Grid a) (active : shift≠0) (p : ℕ) (z : R) (precision : (2:R)^(p+1)=0)
    (row : Fin n) (col : Fin m → Fin n) (onePacket : ∀ c, (place row).1=(place (col c)).1)
    (y₀ : ℕ) (tile : ∀ c, (place (col c)).2.val % 2^(Ssc.D1.gridLevel shift+1)=y₀)
    (crossing : (place row).2.val.testBit (Ssc.D1.gridLevel shift)=y₀.testBit (Ssc.D1.gridLevel shift)) :
    ∃ quotient : ℕ → R, ∀ X : Fin m → R,
      ∑ c, (Ssc.D1.integralPortShift (Ssc.D1.packetCenter a) shift
        (Ssc.D1.packedPort place row (col c))).eval₂ hom z*X c =
      (Finset.range p).sum (fun b => quotient b*(2^(b+1) *
        ∑ c, (((place (col c)).2.val / 2^(Ssc.D1.gridLevel shift+1) : ℕ):R)^b*X c)) := by
  classical
  let base := Ssc.D1.packetCenter a
  let i := Ssc.D1.gridLevel shift
  let x := (place row).2
  let y := fun c => (place (col c)).2
  let q := fun c => (y c).val/2^(i+1)
  have changed : base+shift≠base := fun eq => active (add_left_cancel (eq.trans (add_zero base).symm))
  have gi : Ssc.D1.gridLevel (base+shift-base)=i := by simp [i]
  have geom := ssc_d1_packed_kernel place injective
  have loc (c : Fin m) : ((Ssc.D1.displacementIndex x (y c)).val:ℤ) =
      (base.val:ℤ)+y₀-x.val+2^(Ssc.D1.gridLevel (base+shift-base)+1)*q c := by
    rw [geom.2.1,gi,show base.val=_ from geom.1]
    have decomp := Nat.mod_add_div (y c).val (2^(i+1))
    rw [show (y c).val%2^(i+1)=y₀ from tile c] at decomp
    have e : (y₀:ℤ)+2^(i+1)*(q c:ℤ)=(y c).val := by exact_mod_cast decomp
    push_cast
    linarith
  obtain ⟨quotient,W,rep,sum⟩ := ssc_d1_crossing_form hom base (base+shift) changed p z precision
    x.val y₀ (gi ▸ crossing) q (fun c => Ssc.D1.displacementIndex x (y c)) loc
  have ident (c : Fin m) : Ssc.D1.integralPortShift base shift (Ssc.D1.packedPort place row (col c))=W c := by
    apply Polynomial.map_injective Ssc.D1.dyadicIntegers.subtype Ssc.D1.dyadicIntegers.subtype_injective
    rw [Ssc.D1.packedPort,if_pos (onePacket c),ssc_d1_integral_port,rep]
  refine ⟨quotient,?_⟩
  intro X
  change ∑ c, (Ssc.D1.integralPortShift base shift (Ssc.D1.packedPort place row (col c))).eval₂ hom z*X c =
    (Finset.range p).sum (fun b => quotient b*(2^(b+1)*∑ c, (q c:R)^b*X c))
  simp_rw [ident]
  exact sum X

-- Prove2me | Definitions.hex_d2.hex_4d.Def_RamanujanLostNotebook_PartI_ch07_ch07RatSubst
-- name    : RamanujanLostNotebook_PartI_ch07_ch07RatSubst
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-10-11T04:54:02.454794+00:00
-- url     : https://prove2.me/theorems/d24d854b-35b2-45fb-b465-da4c1273e4e6
-- title:
--   Ramanujan's Lost Notebook Part I, Ch. 7: ch07RatSubst
-- statement:
--   Substitution of a power series T for the generator t of ℚ(t): f ↦ num(f)(T)·(denom(f)(T))⁻¹ in ℚ(t)⟦X⟧. When T has constant coefficient t, denom(f)(T) has the nonzero constant coefficient denom(f)(t), so this is the field embedding f ↦ f(T).
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 7.

import Mathlib

noncomputable section

namespace RamanujanLostNotebook.PartI

/-- Substitution of a power series T for the generator t of ℚ(t): f ↦ num(f)(T)·(denom(f)(T))⁻¹ in ℚ(t)⟦X⟧. When T has constant coefficient t, denom(f)(T) has the nonzero constant coefficient denom(f)(t), so this is the field embedding f ↦ f(T). -/
noncomputable def ch07RatSubst (T : PowerSeries (RatFunc ℚ)) (f : RatFunc ℚ) :
    PowerSeries (RatFunc ℚ) :=
  f.num.eval₂ ((PowerSeries.C : RatFunc ℚ →+* PowerSeries (RatFunc ℚ)).comp
      (algebraMap ℚ (RatFunc ℚ))) T *
    (f.denom.eval₂ ((PowerSeries.C : RatFunc ℚ →+* PowerSeries (RatFunc ℚ)).comp
      (algebraMap ℚ (RatFunc ℚ))) T)⁻¹

end RamanujanLostNotebook.PartI

end


